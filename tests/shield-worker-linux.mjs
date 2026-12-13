// Explicit, offline qualification only. Never invoke against a shared daemon or real submissions.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { readlinkSync } from 'node:fs';
import { check, invocation } from '../tools/shield/worker.mjs';

const [mode, image] = process.argv.slice(2);
if (mode === '--synthetic') {
  assert.equal(process.platform, 'linux');
  assert.equal(process.env.OMA_NO_LOCAL_CHECKS || '0', '0');
  const docker = (script, { replay = false, limits = {}, status = 0 } = {}) => {
    const args = invocation(image, replay).map(a => Object.hasOwn(limits, a) ? limits[a] : a);
    args.splice(-2, 2, '-');
    const child = spawnSync('/usr/bin/docker', args, {
      env: { PATH: '/usr/bin:/bin', HOME: '/nonexistent', DOCKER_CONFIG: '/nonexistent' },
      input: script, encoding: 'utf8', timeout: 60000, killSignal: 'SIGKILL', maxBuffer: 65536,
    });
    assert.equal(child.status, status, 'unexpected synthetic probe status ' + child.status);
    return child.stdout.trim();
  };
  const shared = `
import json, os, resource, runpy, socket, time
from pathlib import Path
w = runpy.run_path('/opt/worker.py')
assert w['constrained'](uid=os.geteuid())
assert os.geteuid() == os.getegid()
assert resource.getrlimit(resource.RLIMIT_CORE) == (0,0)
assert resource.getrlimit(resource.RLIMIT_NOFILE) == (1024,1024)
assert not Path('/var/run/docker.sock').exists()
assert not Path('/run/secrets').exists()
assert not Path('/tmp/shield-canary').exists()
assert not Path('/dev/shm/shield-canary').exists()
assert set(os.environ) <= {'PATH','HOME','HOSTNAME','LANG','LC_CTYPE','TERM'}
for root in ('/opt','/opt/oma','/opt/fc/.lake','/opt/fc/.lake/packages'):
    assert Path(root).is_dir() and Path(root).stat().st_uid == 0
    try:
        (Path(root)/'shield-canary').write_text('private')
    except OSError as e:
        assert e.errno in (13,30)
    else:
        raise AssertionError('unexpected write')
assert all('00000000' not in line.split()[:2] for line in Path('/proc/net/route').read_text().splitlines()[1:])
assert socket.socket().connect_ex(('127.0.0.1',5000)) != 0
Path('/tmp/shield-canary').write_text('synthetic')
Path('/dev/shm/shield-canary').write_text('synthetic')
`;
  const report = `
print(json.dumps([os.getuid(),{n:os.readlink('/proc/self/ns/'+n) for n in ('net','pid','ipc','mnt','cgroup')}]))
`;
  for (const replay of [false, true]) {
    const [uid, namespaces] = JSON.parse(docker(shared + report, { replay }));
    assert.equal(uid, replay ? 65533 : 65534);
    for (const [ns, value] of Object.entries(namespaces))
      assert.notEqual(value, readlinkSync('/proc/self/ns/' + ns));
  }
  console.log('PASS isolated producer and validator, namespaces, mounts, network, UID, environment, limits, caches');
  docker(shared + '\ntime.sleep(10)\n', { limits: { 3000: '1' }, status: 124 });
  docker(shared + '\nos._exit(47)\n', { status: 47 });
  docker(shared + `
import subprocess
children=[]
try:
    for _ in range(18):
        children.append(subprocess.Popen(['/bin/sleep','5']))
except BlockingIOError:
    assert len(children) >= 1
else:
    raise AssertionError('no PID limit')
finally:
    for c in children: c.terminate()
    for c in children: c.wait()
`, { limits: { '--pids-limit=128': '--pids-limit=16' } });
  docker(shared + '\na = bytearray(160 * 1024**2)\n', {
    limits: { '--memory=8g': '--memory=96m', '--memory-swap=8g': '--memory-swap=96m' }, status: 137,
  });
  docker(shared);
  console.log('PASS deadline, crash, reduced PID and memory ceilings, fresh tmp and shm after termination');
  const fixtures = spawnSync('/usr/bin/python3', ['-IB', '-c', `
import runpy, json
d = runpy.run_path("tests/shield-worker.py")
print(json.dumps({k:d[k] for k in ("GOOD","DISPROOF","REDUCTION","MERGED","STEP","VALUE","STATEMENT")}))
`], { encoding: 'utf8' });
  assert.equal(fixtures.status, 0);
  const f = JSON.parse(fixtures.stdout);
  const cases = [
    ['proofs/synthetic.lean', f.GOOD, true],
    ['proofs/synthetic.lean', f.GOOD.replace('rfl', 'exact True.intro'), false],
    ['proofs/synthetic.lean', f.GOOD.replace('rfl', 'sorry'), false],
    ['proofs/synthetic.lean', f.GOOD, true],
    ['proofs/negative.lean', f.DISPROOF, true],
    ['reductions/synthetic.R1.lean', f.REDUCTION, false],
    ['proofs/replacement.lean', f.GOOD, false],
    ['proofs/extra.lean', f.MERGED, true],
    ['proofs/synthetic.R2.H1.lean', f.STEP, true],
    ['proofs/value.lean', f.VALUE, false],
    ['proofs/Erdos142.erdos_142.lean', f.VALUE, false],
  ];
  const paths = [...new Set(cases.map(([path]) => path))];
  const pins = JSON.parse(docker(`
import runpy, json
from pathlib import Path
root = Path('/opt/oma')
assert (root/'BASE').read_text().strip() == 'a' * 40
pins = runpy.run_path('/opt/worker.py')['pins']
print(json.dumps([p for p,_,_ in pins('a' * 40, ${JSON.stringify(paths)}, lambda f: (root/f).read_bytes())]))
`));
  const policy = { image, targets: pins };
  let first, failures = 0;
  for (const [path, content, expected] of cases) {
    const { path: _, ...target } = pins.find(p => p.path === path);
    const start = Date.now();
    const result = await check({ target, files: [{ path, content }] }, policy);
    const ok = expected ? result.result === 'verified' && /^[0-9a-f]{64}$/.test(result.validation)
                        : result === 'review';
    if (!ok) failures++;
    if (path === 'proofs/synthetic.lean' && ok && expected) {
      if (first) assert.deepEqual(first, result);
      first = result;
    }
    console.log(ok ? 'PASS' : 'FAIL', path, result.result ?? result, Date.now() - start, 'ms');
  }
  const { path, ...target } = pins[0];
  const files = [{ path, content: f.GOOD }];
  assert.equal(await check({ target: { ...target, statement: '0'.repeat(64) }, files }, policy), 'review');
  assert.equal(await check({ target: { ...target, problem: null },
    files: [{ path: 'statements/extra.lean', content: f.STATEMENT }] }, policy), 'review');
  assert.equal(await check({ target, files: [...files, ...files] }, policy), 'review');
  console.log('PASS changed statement identity, unreviewed translation and bundle held');
  assert.equal(failures, 0);
}
