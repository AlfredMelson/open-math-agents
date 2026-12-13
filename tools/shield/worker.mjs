// The broker alone opens the envelope. Only candidate bytes, public pins and
// (on replay) bounded proof data cross the private, log-free stdin/stdout pipes.
import { spawn } from 'node:child_process';
import { digest, hash, random, validateFiles } from './protocol.mjs';

const imagePin = /^[a-z0-9][a-z0-9./:_-]*@sha256:[0-9a-f]{64}$/;
const certificateLimit = 8 * 1024 * 1024;

export function invocation(image, replay = false) {
  if (typeof image !== 'string' || !imagePin.test(image)) throw new Error('Unpinned worker');
  return [
    '--host=unix:///var/run/docker.sock', 'run', '--pull=never', '--rm', '--interactive',
    replay ? '--user=65533:65533' : '--user=65534:65534',
    '--network=none', '--ipc=private', '--cgroupns=private',
    '--read-only', '--no-healthcheck',
    '--cap-drop=ALL', '--security-opt=no-new-privileges', '--log-driver=none',
    '--pids-limit=128', '--cpus=2', '--memory=8g', '--memory-swap=8g',
    '--ulimit=core=0:0', '--ulimit=nofile=1024:1024',
    '--tmpfs=/tmp:rw,noexec,nosuid,nodev,size=3g,mode=1777',
    '--entrypoint=/usr/bin/timeout', image, '--kill-after=15', replay ? '450' : '3000',
    '/usr/bin/python3', '-I', '/opt/worker.py', replay ? 'replay' : 'run',
  ];
}

function isolated(image, input, replay) {
  return new Promise(resolve => {
    const child = spawn('/usr/bin/docker', invocation(image, replay), {
      stdio: ['pipe', 'pipe', 'ignore'], timeout: replay ? 490000 : 3040000, killSignal: 'SIGKILL',
      env: { PATH: '/usr/bin:/bin', HOME: '/nonexistent', DOCKER_CONFIG: '/nonexistent' },
    });
    let count = 0;
    const output = Buffer.alloc(replay ? 64 : certificateLimit);
    child.on('error', () => resolve('retry'));
    child.stdin.on('error', () => resolve('retry'));
    child.stdout.on('error', () => resolve('retry'));
    child.stdout.on('data', chunk => {
      count += chunk.length;
      // Drain excess without retaining it. Both containers have their own deadline.
      if (count <= output.length) chunk.copy(output, count - chunk.length);
    });
    child.on('close', code => {
      if (code === 72 || code === 73) return resolve('review');
      if (code !== 71) return resolve('retry');
      resolve(count && count <= output.length ? output.subarray(0, count) : 'review');
    });
    child.stdin.end(JSON.stringify(input));
  });
}

export async function check(job, policy) {
  try {
    if (!Array.isArray(job.files) || job.files.length !== 1 || !job.target?.problem) return 'review';
    try { validateFiles(job.target, job.files); } catch { return 'review'; }
    const { path, content } = job.files[0];
    const { problem, statement, proposition, base } = job.target;
    if (path.startsWith('statements/')) return 'review';
    const pinned = policy.targets.filter(t => t.path === path && t.base === base);
    if (pinned.length !== 1 || pinned[0].problem !== problem ||
        pinned[0].statement !== statement || pinned[0].proposition !== proposition) return 'review';
    if (process.platform !== 'linux' || (process.env.OMA_NO_LOCAL_CHECKS || '0') !== '0') return 'retry';
    const image = policy.image;
    const input = { problem, statement, proposition, base, path, content };
    const proof = await isolated(image, input, false);
    if (!Buffer.isBuffer(proof)) return proof;
    // The producer has exited before this challenge exists. Its exit, verdict
    // and certificate carry no authority. The second container rechecks the
    // broker's original input and never executes submitted Lean.
    const challenge = random();
    const response = await isolated(image, { input, challenge, proof: proof.toString('base64') }, true);
    if (!Buffer.isBuffer(response)) return response;
    const certificate = digest(proof);
    if (!response.equals(Buffer.from(digest(challenge + certificate)))) return 'review';
    const validation = hash('validation', { image, target: job.target, files: job.files, certificate });
    return { result: 'verified', validation };
  } catch {
    return 'retry';
  }
}
