// Private broker only. The caller authenticates and opens the receipt-bound envelope.
// The disposable checker gets a single file by pipe, never the broker's credentials.
import { spawn } from 'node:child_process';
import { validateFiles } from './protocol.mjs';

const imagePin = /^[a-z0-9][a-z0-9./:_-]*@sha256:[0-9a-f]{64}$/;

export function invocation(image) {
  if (typeof image !== 'string' || !imagePin.test(image)) throw new Error('Unpinned worker');
  return [
    '--host=unix:///var/run/docker.sock', 'run', '--pull=never', '--rm', '--interactive',
    '--user=65534:65534', '--network=none', '--ipc=private', '--cgroupns=private',
    '--read-only', '--no-healthcheck',
    '--cap-drop=ALL', '--security-opt=no-new-privileges', '--log-driver=none',
    '--pids-limit=128', '--cpus=2', '--memory=8g', '--memory-swap=8g',
    '--ulimit=core=0:0', '--ulimit=nofile=1024:1024',
    '--tmpfs=/tmp:rw,noexec,nosuid,nodev,size=3g,mode=1777',
    '--entrypoint=/usr/bin/timeout', image, '--kill-after=15', '3400',
    '/usr/bin/python3', '-I', '/opt/worker.py', 'run',
  ];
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
    const args = invocation(policy.image);
    const input = JSON.stringify({ problem, statement, proposition, base, path, content });
    return await new Promise(resolve => {
      // Even if the broker disappears the timeout INSIDE the container still applies.
      const child = spawn('/usr/bin/docker', args, {
        stdio: ['pipe', 'ignore', 'ignore'], timeout: 3460000, killSignal: 'SIGKILL',
        env: { PATH: '/usr/bin:/bin', HOME: '/nonexistent', DOCKER_CONFIG: '/nonexistent' },
      });
      child.on('error', () => resolve('retry'));
      child.stdin.on('error', () => resolve('retry'));
      child.on('close', code => {
        // A container crash, ordinary exit 0 or a line of output is never a verdict.
        resolve(({ 71: 'verified', 72: 'invalid', 73: 'review' })[code] ?? 'retry');
      });
      child.stdin.end(input);
    });
  } catch {
    return 'retry';
  }
}
