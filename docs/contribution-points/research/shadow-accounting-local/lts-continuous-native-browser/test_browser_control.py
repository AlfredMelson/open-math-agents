"""Offline unit controls for the fixed, private stage protocol; no PostgreSQL claims."""
from copy import deepcopy
from pathlib import Path
import hashlib,json,os,sys,tempfile,unittest
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'additions/scripts/recognition-integration'))
from continuous_browser_control import StageControl,snapshot,publish_file,read_private
from prepare_browser import hook_fixture, FIXTURE_SHA, sha

def records():
    # Distinct synthetic record identities; these are tests of the controller,
    # not a replacement for the database fixture.
    amounts=[2000,2730,300,300,300,300]+[300]*44+[300,700]
    return [{'id':f'fixture:{i}','status':'recognized','provenance':'synthetic','earned':False,
        'contributors':[{'id':'github:101'}], 'valuation':{'amountMinor':a,'resultDigest':hashlib.sha256(str(i).encode()).hexdigest(),'allocations':[{'contributorId':'github:101','amountMinor':a}]}} for i,a in enumerate(amounts)]

def state(stage):
    all_records=records();count,total={1:(49,18830),2:(50,19130),3:(52,20130)}[stage]
    # One 300 successor, then two 300 and 700 pending movements.
    seen=all_records[:count] if stage<3 else all_records
    return snapshot(stage,seen,{'epoch':stage+1,'generation':stage,'digest':str(stage)*64,'expiresAt':'2099-01-01T00:00:00Z'},{'movements':count,'totalMinor':total,'balances':{'github:101':total}},[r['id'] for r in all_records])

class Control(unittest.TestCase):
    def setUp(self):
        self.path=Path(self.enterContext(tempfile.TemporaryDirectory())).resolve();self.control=StageControl(self.path)
    def request(self,name,raw=None):publish_file(self.path/(name+'.request'),raw or name+'\n')
    def open(self):self.control.announce(state(1))
    def test_exact_three_stages_and_withdraw(self):
        for stage,command in [(1,'advance-successor'),(2,'settle-outstanding'),(3,'withdraw')]:
            value=state(stage);self.control.announce(value);self.assertEqual(json.loads(read_private(self.path/f'stage-{stage}.json')),value)
            self.assertFalse(self.control.poll());self.request(command);self.assertTrue(self.control.poll())
        self.control.announce({'stage':4,'status':'withdrawn','earned':False});self.request('finish');self.assertTrue(self.control.poll());self.control.finish()
        self.assertEqual(json.loads(read_private(self.path/'finished.json')),{'status':'finished','stages':4,'earned':False})
    def test_reject_out_of_order_future(self):
        self.open();self.request('withdraw');self.assertRaisesRegex(ValueError,'future command',self.control.poll)
    def test_reject_premature_command(self):
        self.request('advance-successor');self.assertRaisesRegex(ValueError,'Premature',self.open)
    def test_wrong_command_bytes(self):
        self.open();self.request('advance-successor','other\n');self.assertRaisesRegex(ValueError,'Invalid qualification command',self.control.poll)
    def test_symlink_refused(self):
        self.open();p=self.path/'other';publish_file(p,'advance-successor\n');(self.path/'advance-successor.request').symlink_to(p)
        self.assertRaises(OSError,self.control.poll)
    def test_public_request_refused(self):
        self.open();self.request('advance-successor');(self.path/'advance-successor.request').chmod(0o644);self.assertRaisesRegex(ValueError,'Unsafe',self.control.poll)
    def test_duplicate_consumption(self):
        self.open();self.request('advance-successor');self.assertTrue(self.control.poll());self.assertRaisesRegex(ValueError,'already consumed',self.control.poll)
    def test_immutable_stage(self):
        self.open();p=self.path/'stage-1.json';self.assertRaises(FileExistsError,publish_file,p,'tampered')
        self.assertEqual(json.loads(p.read_bytes()),state(1))
    def test_no_premature_finish(self):
        self.open();self.assertRaisesRegex(ValueError,'Incomplete',self.control.finish)
    def test_previous_record_changed(self):
        self.open();self.request('advance-successor');self.control.poll();changed=state(2);changed['records'][0]['title']='different';self.assertRaisesRegex(ValueError,'Previously posted',self.control.announce,changed)
    def test_bad_balances_and_allocation(self):
        r=records();cut={'epoch':1,'generation':1,'digest':'a'*64};audit={'movements':49,'totalMinor':18830,'balances':{'github:101':18830}};ids=[x['id'] for x in r]
        wrong=deepcopy(audit);wrong['balances']['github:101']-=1;self.assertRaisesRegex(ValueError,'sum differs',snapshot,1,r[:49],cut,wrong,ids)
        r[0]['valuation']['allocations'][0]['amountMinor']-=1;self.assertRaisesRegex(ValueError,'allocation mismatch',snapshot,1,r[:49],cut,audit,ids)
    def test_qualified_fixture_hook_preserves_assertions(self):
        import zipfile
        archive=ROOT/'uninterrupted-v2.zip'
        with zipfile.ZipFile(archive) as z:original=z.read('lts-uninterrupted-recognition-v2/additions/tests/test_recognition_overlap_postgres.py')
        self.assertEqual(hashlib.sha256(original).hexdigest(),FIXTURE_SHA)
        patched=hook_fixture(original.decode());compile(patched,'qualified-fixture-with-observers','exec')
        # Original assertions are retained verbatim; hooks only follow each complete publication.
        import ast
        def asserts(src):return [ast.dump(x) for x in ast.walk(ast.parse(src)) if isinstance(x,ast.Call) and isinstance(x.func,ast.Attribute) and x.func.attr.startswith('assert')]
        self.assertEqual(sorted(asserts(original.decode())),sorted(asserts(patched)))

if __name__=='__main__':unittest.main(verbosity=2)
