"""One-shot local test withdrawal; no process inspection inside browser sandbox."""
from pathlib import Path
import os
import re
import signal
import stat
import subprocess


class PublisherControl:
    def __init__(self, directory, launcher, publisher_pid, reader_port, env):
        self.directory = Path(directory)
        self.directory.mkdir(mode=0o700)
        self.launcher = launcher
        self.pid = int(publisher_pid)
        self.port = int(reader_port)
        self.env = env
        self.sent = False
        self.verify_publisher()

    def verify_publisher(self):
        # Do not signal a PID supplied by a browser, a URL or an old run.
        if self.launcher.poll() is not None or self.pid <= 1 or self.pid == self.launcher.pid:
            raise RuntimeError('No live publisher child in this qualification invocation')
        command = subprocess.run(['/bin/ps', '-ww', '-p', str(self.pid), '-o', 'ppid=', '-o', 'pgid=', '-o', 'command='],
                                 env=self.env, check=True, capture_output=True, text=True, timeout=5).stdout.strip()
        parts = command.split(None, 2)
        if len(parts) != 3 or not all(part.isdecimal() for part in parts[:2]):
            raise RuntimeError('Publisher process identity not available')
        parent, group = map(int, parts[:2])
        if (parent, group) != (self.launcher.pid, self.launcher.pid) or os.getpgid(self.pid) != group:
            raise RuntimeError('Publisher is not a child of the owned launcher session')
        # The frozen launcher creates this unique path and passes these exact
        # local arguments. Check them again immediately before the signal.
        args = parts[2].split()
        scripts = [arg for arg in args if re.fullmatch(r'(?:/private)?/tmp/lts-integrated-review\.[A-Za-z0-9]+/site/scripts/recognition-integration/review_service\.py', arg)]
        if len(scripts) != 1:
            raise RuntimeError('Publisher is not the private native review service')
        root = Path(scripts[0]).parents[3]
        for name, value in (('--port', str(self.port)), ('--token-file', str(root/'reader-token')), ('--scratch', str(root/'database'))):
            if args.count(name) != 1 or args.index(name)+1 >= len(args) or args[args.index(name)+1] != value:
                raise RuntimeError('Publisher arguments do not match this private review: '+name)
        if self.launcher.poll() is not None:
            raise RuntimeError('Publisher launcher exited before authorization')

    def poll(self):
        if self.sent:
            return
        request = self.directory/'withdraw.request'
        try:
            info = request.lstat()
        except FileNotFoundError:
            return
        if not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid() or info.st_mode & 0o077 or info.st_size > 9:
            raise RuntimeError('Unsafe withdrawal request file')
        if info.st_size == 0:
            return  # The browser may have created the file but not written it yet.
        if request.read_bytes() != b'withdraw\n':
            raise RuntimeError('Invalid withdrawal request; no signal sent')
        ack = self.directory/'withdraw.sent'
        if ack.exists() or ack.is_symlink():
            raise RuntimeError('Unexpected withdrawal acknowledgement')
        self.verify_publisher()
        os.kill(self.pid, signal.SIGUSR1)
        self.sent = True
        # Publish the acknowledgement atomically after the actual OS call.
        temp = self.directory/'withdraw.sent.tmp'
        with temp.open('xb') as stream:
            os.fchmod(stream.fileno(), 0o600)
            stream.write(b'sent\n')
        temp.replace(ack)
        print('Sent withdrawal signal to verified private publisher', self.pid, flush=True)

    def finish(self):
        if not self.sent:
            raise RuntimeError('Browser qualification never exercised withdrawal')
        self.verify_publisher()  # A crashed publisher is not successful withdrawal.
