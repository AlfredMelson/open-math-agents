"""Qualification controller regressions, independent of PostgreSQL or macOS."""
from pathlib import Path
from types import SimpleNamespace
import os
import signal
import tempfile
import subprocess
import sys
import time
import uuid
import shutil
import unittest
from unittest.mock import patch, Mock
from publisher_control import PublisherControl


class ControlTests(unittest.TestCase):
    def setUp(self):
        self.temp = self.enterContext(tempfile.TemporaryDirectory())
        self.directory = Path(self.temp)/'control'
        self.launcher = Mock(pid=3456)
        self.launcher.poll.return_value = None
        self.command = ('3456 3456 /usr/bin/python3 -B '
            '/private/tmp/lts-integrated-review.Abc123/site/scripts/recognition-integration/review_service.py '
            '--port 8852 --token-file /private/tmp/lts-integrated-review.Abc123/reader-token '
            '--scratch /private/tmp/lts-integrated-review.Abc123/database --pg-bin /local/bin --node /local/node')
        self.ps = self.enterContext(patch('publisher_control.subprocess.run', side_effect=lambda *a, **k: SimpleNamespace(stdout=self.command)))
        self.group = self.enterContext(patch('publisher_control.os.getpgid', return_value=3456))
        self.kill = self.enterContext(patch('publisher_control.os.kill'))
    def control(self):
        return PublisherControl(self.directory, self.launcher, 4567, 8852, {})
    def request(self, content=b'withdraw\n'):
        p = self.directory/'withdraw.request'
        p.write_bytes(content); p.chmod(0o600)
    def test_exactly_one_signal_and_atomic_ack(self):
        c=self.control(); c.poll(); self.kill.assert_not_called(); self.request(); c.poll(); c.poll(); c.finish()
        self.kill.assert_called_once_with(4567,signal.SIGUSR1)
        self.assertEqual((self.directory/'withdraw.sent').read_bytes(),b'sent\n')
        self.assertFalse((self.directory/'withdraw.sent.tmp').exists())
        self.assertEqual(self.ps.call_count,3)
    def test_wrong_parent(self):
        self.command=self.command.replace('3456 3456','5555 3456',1)
        with self.assertRaisesRegex(RuntimeError,'not a child'):self.control()
        self.kill.assert_not_called()
    def test_wrong_process_group(self):
        self.group.return_value=9999
        with self.assertRaisesRegex(RuntimeError,'not a child'):self.control()
        self.kill.assert_not_called()
    def test_wrong_port(self):
        self.command=self.command.replace('--port 8852','--port 8853')
        with self.assertRaisesRegex(RuntimeError,'arguments'):self.control()
        self.kill.assert_not_called()
    def test_wrong_script(self):
        self.command=self.command.replace('review_service.py','other.py')
        with self.assertRaisesRegex(RuntimeError,'private native'):self.control()
        self.kill.assert_not_called()
    def test_wrong_token_path(self):
        self.command=self.command.replace('/reader-token','/other-token')
        with self.assertRaisesRegex(RuntimeError,'arguments'):self.control()
        self.kill.assert_not_called()
    def test_identity_changed_after_preflight(self):
        c=self.control();self.request();self.command=self.command.replace('3456 3456','7890 3456',1)
        with self.assertRaisesRegex(RuntimeError,'not a child'):c.poll()
        self.kill.assert_not_called()
    def test_empty_request_is_not_a_signal(self):
        c=self.control();self.request(b'');c.poll();self.kill.assert_not_called();self.request();c.poll()
        self.kill.assert_called_once()
    def test_invalid_request(self):
        c=self.control();self.request(b'invalid\n')
        with self.assertRaisesRegex(RuntimeError,'Invalid withdrawal'):c.poll()
        self.kill.assert_not_called()
    def test_symlink_request(self):
        c=self.control();other=Path(self.temp)/'other';other.write_bytes(b'withdraw\n');other.chmod(0o600)
        (self.directory/'withdraw.request').symlink_to(other)
        with self.assertRaisesRegex(RuntimeError,'Unsafe withdrawal'):c.poll()
        self.kill.assert_not_called()
    def test_exited_launcher(self):
        c=self.control();self.request();self.launcher.poll.return_value=1
        with self.assertRaisesRegex(RuntimeError,'No live publisher'):c.poll()
        self.kill.assert_not_called()
    def test_no_withdrawal_cannot_finish(self):
        c=self.control()
        with self.assertRaisesRegex(RuntimeError,'never exercised'):c.finish()
        self.kill.assert_not_called()
    def test_crashed_publisher_cannot_finish(self):
        c=self.control();self.request();c.poll();self.launcher.poll.return_value=1
        with self.assertRaisesRegex(RuntimeError,'No live publisher'):c.finish()
    def test_ack_cannot_precede_signal(self):
        c=self.control();self.request();(self.directory/'withdraw.sent').write_bytes(b'sent\n')
        with self.assertRaisesRegex(RuntimeError,'Unexpected withdrawal'):c.poll()
        self.kill.assert_not_called()


class RealChildControlTest(unittest.TestCase):
    def test_actual_signal_to_private_child_only(self):
        # Exercise /bin/ps parsing, process group and actual signal delivery
        # outside a sandbox. This is a dummy child, not PostgreSQL or the site.
        root=Path('/tmp')/('lts-integrated-review.'+uuid.uuid4().hex)
        root.mkdir(mode=0o700)
        self.addCleanup(shutil.rmtree,root)
        script=root/'site/scripts/recognition-integration/review_service.py'
        script.parent.mkdir(parents=True)
        ready=root/'ready'; received=root/'received'
        script.write_text("import signal,time\nfrom pathlib import Path\nroot=Path(__file__).parents[3]\ndef mark(*_):\n    temp=root/'received.tmp'\n    temp.write_text('signal received')\n    temp.replace(root/'received')\nsignal.signal(signal.SIGUSR1,mark)\n(root/'ready').write_text('ready')\nwhile True:time.sleep(.1)\n")
        launcher=subprocess.Popen(['/bin/sh','-c','"$@" & echo $!; wait','local-test',sys.executable,str(script),'--port','8852','--token-file',str(root/'reader-token'),'--scratch',str(root/'database')],stdout=subprocess.PIPE,text=True,start_new_session=True)
        def stop():
            if launcher.poll() is None:
                os.killpg(launcher.pid,signal.SIGTERM)
                launcher.wait(timeout=5)
            launcher.stdout.close()
        self.addCleanup(stop)
        child=int(launcher.stdout.readline())
        deadline=time.monotonic()+5
        while not ready.exists() and time.monotonic()<deadline:time.sleep(.02)
        self.assertTrue(ready.exists())
        c=PublisherControl(root/'control',launcher,child,8852,dict(os.environ))
        request=c.directory/'withdraw.request';request.write_bytes(b'withdraw\n');request.chmod(0o600)
        c.poll()
        while not received.exists() and time.monotonic()<deadline:time.sleep(.02)
        self.assertEqual(received.read_text(),'signal received')
        c.finish()


if __name__=='__main__':unittest.main(verbosity=2)
