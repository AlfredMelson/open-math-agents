"""Offline red-team fixtures only, not a real database/browser result."""
from pathlib import Path
import sys,tempfile,unittest,os,json
from copy import deepcopy
HERE=Path(__file__).resolve().parent
BASE=Path(sys.argv.pop(1)).resolve(strict=True)
sys.path[:0]=[str(HERE/'additions/scripts/recognition-integration'),str(BASE/'additions/scripts/recognition-integration')]
from revision_browser_control import RevisionControl,snapshot,ACTIONS
S=json.loads((HERE/'testdata/stages.json').read_text())

def check(s):
    audit={k:s[k] for k in ('earned','movements','totalMinor','balances')}
    return snapshot(s['stage'],s['records'],s['cut'],audit,s['workId'])
class Control(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.addCleanup(self.tmp.cleanup);self.p=Path(self.tmp.name).resolve();self.control=RevisionControl(self.p)
    def command(self,n,content=None):
        p=self.p/(ACTIONS[n]+'.request');p.write_text(content or ACTIONS[n]+'\n');p.chmod(0o600)
    def test_exact_sequence(self):
        for s in S:
            if s['stage']<7:self.assertEqual(check(s),s)
            self.control.announce(s);self.assertFalse(self.control.poll());self.command(s['stage']);self.assertTrue(self.control.poll())
        self.control.finish();self.assertEqual(json.loads((self.p/'finished.json').read_text()),{'status':'finished','stages':7,'earned':False})
    def test_wrong_amount(self):
        s=deepcopy(S[2]);s['records'][0]['valuation']['amountMinor']=1000
        with self.assertRaisesRegex(ValueError,'Incorrect current'):check(s)
    def test_duplicate_head(self):
        s=deepcopy(S[2]);s['records'][1]=deepcopy(s['records'][0])
        with self.assertRaisesRegex(ValueError,'Duplicate or missing head'):check(s)
    def test_ownership_transfer(self):
        s=deepcopy(S[3]);s['records'][0]['valuation']['allocations']=[{'contributorId':'github:101','amountMinor':150},{'contributorId':'github:202','amountMinor':150}]
        with self.assertRaisesRegex(ValueError,'Incorrect current'):check(s)
    def test_forged_history(self):
        s=deepcopy(S[5]);s['records'][0]['valuation']['explanation'][0]['detail']='0.00 hypothetical points; allocations: none.'
        with self.assertRaisesRegex(ValueError,'historical allocation'):check(s)
    def test_reversal_cannot_have_current_allocation(self):
        s=deepcopy(S[5]);s['records'][0]['valuation']['allocations']=[{'contributorId':'github:101','amountMinor':1}]
        with self.assertRaisesRegex(ValueError,'Incorrect current'):check(s)
    def test_unrelated_modified(self):
        for s in S[:2]:self.control.announce(s);self.command(s['stage']);self.assertTrue(self.control.poll())
        s=deepcopy(S[2]);s['records'][1]['summary']='tampered'
        with self.assertRaisesRegex(ValueError,'Unrelated record'):self.control.announce(s)
    def test_future_command(self):
        self.control.announce(S[0]);self.command(2)
        with self.assertRaisesRegex(ValueError,'Out-of-order future command'):self.control.poll()
    def test_symlink_request(self):
        self.control.announce(S[0]);p=self.p/'other';p.write_text('advance-successor\n');(self.p/'advance-successor.request').symlink_to(p)
        with self.assertRaises(OSError):self.control.poll()
    def test_incomplete_finish(self):
        self.control.announce(S[0]);self.command(1,'wrong\n')
        with self.assertRaisesRegex(ValueError,'Invalid qualification command'):self.control.poll()
        with self.assertRaisesRegex(ValueError,'Incomplete'):self.control.finish()
if __name__=='__main__':unittest.main(verbosity=2)
