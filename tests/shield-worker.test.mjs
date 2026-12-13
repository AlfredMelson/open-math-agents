import test from 'node:test';
import assert from 'node:assert/strict';
import { EventEmitter } from 'node:events';
import childProcess from 'node:child_process';
import { syncBuiltinESMExports } from 'node:module';
import { digest, hash } from '../tools/shield/protocol.mjs';
import { check, invocation } from '../tools/shield/worker.mjs';

const target = { problem: 'synthetic', statement: '1'.repeat(64), proposition: '2'.repeat(64), base: '3'.repeat(40) };
const file = { path: 'proofs/synthetic.lean', content: '-- synthetic worker canary' };
const image = 'registry.invalid/fixture@sha256:' + '4'.repeat(64);
const policy = { image, targets: [{ ...target, path: file.path }] };
const job = { target, files: [file], account: 'never-forward-this', secret: 'mock-key' };

test('only an immutable offline image with private scratch and capped resources', () => {
  for (const bad of [undefined, 'latest', 'x:1.0', 'x@sha256:0123', '--privileged@sha256:' + '5'.repeat(64)])
    assert.throws(() => invocation(bad));
  const args = invocation(image);
  assert.ok(args.includes(image));
  for (const required of ['--network=none', '--pull=never', '--cap-drop=ALL', '--user=65534:65534',
      '--security-opt=no-new-privileges', '--read-only', '--rm', '--pids-limit=128',
      '--log-driver=none', '--cpus=2', '--memory=8g', '--memory-swap=8g', '--ulimit=core=0:0',
      '--tmpfs=/tmp:rw,noexec,nosuid,nodev,size=3g,mode=1777', '--entrypoint=/usr/bin/timeout'])
    assert.ok(args.includes(required), required);
  assert.ok(!args.some(x => /^(-v|--mount|--volume|--env|--privileged|--pid=host)/.test(x)));
});

test('broker forwards one pinned file via stdin, ignores logs, and requires an independent replay', async t => {
  const descriptor = Object.getOwnPropertyDescriptor(process, 'platform');
  const previous = process.env.OMA_NO_LOCAL_CHECKS;
  let exit, sent, replayExit = 71, challengeValid = true, certificate = 'synthetic data';
  const mock = t.mock.method(childProcess, 'spawn', (exe, args, options) => {
    assert.equal(exe, '/usr/bin/docker');
    const replay = args.at(-1) === 'replay';
    assert.deepEqual(args, invocation(image, replay));
    assert.deepEqual(options.stdio, ['pipe', 'pipe', 'ignore']);
    assert.deepEqual(Object.keys(options.env).sort(), ['DOCKER_CONFIG', 'HOME', 'PATH']);
    assert.ok(options.timeout > 0);
    const child = new EventEmitter();
    child.stdin = new EventEmitter();
    child.stdout = new EventEmitter();
    child.stdin.end = input => {
      if (replay) {
        const request = JSON.parse(input);
        assert.deepEqual(request.input, sent);
        assert.equal(Buffer.from(request.proof, 'base64').toString(), certificate);
        const reply = challengeValid ? digest(request.challenge + digest(certificate)) : '0'.repeat(64);
        child.stdout.emit('data', Buffer.from(reply));
        return child.emit('close', replayExit);
      }
      sent = JSON.parse(input);
      child.stdout.emit('data', Buffer.from(certificate));
      if (exit === 'error') child.emit('error', new Error(file.content));
      else child.emit('close', exit);
    };
    return child;
  });
  try {
    syncBuiltinESMExports();
    // Only the stand-in can run here, including when this test runs on a non-Linux host.
    Object.defineProperty(process, 'platform', { value: 'linux' });
    process.env.OMA_NO_LOCAL_CHECKS = '1';
    assert.equal(await check(job, policy), 'retry');
    process.env.OMA_NO_LOCAL_CHECKS = '0';
    for (const input of [
        { ...job, files: [file, file] },
        { ...job, files: [{ ...file, path: '../escape' }] },
        { ...job, files: [{ ...file, content: '\ud800' }] },
        ...Object.keys(target).map(key => ({ ...job, target: { ...target, [key]: '0'.repeat(target[key].length) } })),
    ]) assert.equal(await check(input, policy), 'review');
    assert.equal(await check(job, { ...policy, targets: [...policy.targets, ...policy.targets] }), 'review');
    assert.equal(await check(job, { ...policy, image: 'untrusted' }), 'retry');
    assert.equal(mock.mock.callCount(), 0);
    for (const [status, answer] of [[72, 'review'], [73, 'review'],
        ...[0, 1, 74, 124, 125, 137, null, 'error'].map(code => [code, 'retry'])]) {
      exit = status;
      sent = null;
      assert.equal(await check(job, policy), answer);
      assert.deepEqual(sent, { ...file, ...target });
    }
    exit = 71;
    assert.deepEqual(await check(job, policy), { result: 'verified', validation:
      hash('validation', { image, target, files: [file], certificate: digest(certificate) }) });
    challengeValid = false;
    assert.equal(await check(job, policy), 'review');
    challengeValid = true;
    replayExit = 137;
    assert.equal(await check(job, policy), 'retry');
    replayExit = 73;
    assert.equal(await check(job, policy), 'review');
    const before = mock.mock.callCount();
    certificate = '';
    assert.equal(await check(job, policy), 'review');
    certificate = 'a'.repeat(8 * 1024 * 1024 + 1);
    assert.equal(await check(job, policy), 'review');
    assert.equal(mock.mock.callCount(), before + 2);
  } finally {
    mock.mock.restore();
    syncBuiltinESMExports();
    Object.defineProperty(process, 'platform', descriptor);
    if (previous === undefined) delete process.env.OMA_NO_LOCAL_CHECKS;
    else process.env.OMA_NO_LOCAL_CHECKS = previous;
  }
});
