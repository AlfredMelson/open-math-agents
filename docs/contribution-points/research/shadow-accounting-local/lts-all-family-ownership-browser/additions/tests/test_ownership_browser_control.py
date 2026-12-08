"""Offline mutation/handshake checks; never represented as live browser evidence."""
from copy import deepcopy
from datetime import datetime, timedelta, timezone
from pathlib import Path
import hashlib, json, os, sys, tempfile, unittest
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'scripts/recognition-integration'))
from ownership_browser_control import Control, snapshot, publish_file, wire

def dg(s):return hashlib.sha256(s.encode()).hexdigest()
def fixture():
    rows=[];balances={}
    for i in range(52):
        family=('expanded','mathematical','e02','e01m')[i] if i<4 else 'expanded';amount=4830 if i==51 else 300;old=['github:101','github:202'];new=['github:303','github:404'] if i<4 else old;ev=[];ex=[]
        for j,actors in enumerate([old,new] if i<4 else [old]):
            md=dg(f'move{i}:{j}');vd=dg(f'valuation{i}:{j}');label=('Original ownership allocation','Corrected ownership allocation')[j];ev.append({'id':md,'label':label,'summary':f'Exact movement {md}; valuation {vd}.','url':None});ex.append({'label':label,'detail':f'{amount//100}.{amount%100:02d} hypothetical points; allocations: '+', '.join(f'{a}={amount//2//100}.{amount//2%100:02d}' for a in actors)+'.'})
        ex.append({'label':'Point status','detail':'Synthetic shadow movement. No award was issued.'});rows.append({'id':family+':'+dg(str(i)),'targetId':'fixture-target','status':'corrected' if i<4 else 'recognized','accounting':'corrected' if i<4 else 'disabled','provenance':'synthetic','earned':False,'contributors':[{'id':a,'handle':'fixture-'+a[7:],'role':'Current synthetic beneficiary'} for a in new],'evidence':ev,'valuation':{'amountMinor':amount,'allocations':[{'contributorId':a,'amountMinor':amount//2} for a in new],'explanation':ex,'resultDigest':vd}})
        for a in new:balances[a]=balances.get(a,0)+amount//2
    cut={'epoch':2,'generation':1,'digest':dg('cut'),'expiresAt':(datetime.now(timezone.utc)+timedelta(seconds=240)).isoformat()};audit={'movements':56,'totalMinor':20130,'balances':balances,'earned':False};return sorted(rows,key=lambda r:r['id']),cut,audit

class ControlTest(unittest.TestCase):
    def setUp(self):
        self.tmp=self.enterContext(tempfile.TemporaryDirectory());self.path=Path(self.tmp).resolve();self.path.chmod(0o700)
    def record(self):return snapshot(*fixture())
    def corrupt(self,change):
        rows,cut,audit=fixture();change(rows,cut,audit)
        with self.assertRaises((ValueError,KeyError,TypeError)):snapshot(rows,cut,audit)
    def test_exact_snapshot(self):
        s=self.record();self.assertEqual((s['recordCount'],s['currentShares'],s['movements'],s['totalMinor']),(52,104,56,20130));self.assertEqual(s['formerActors'],['github:101','github:202']);self.assertEqual(s['currentActors'],['github:303','github:404'])
    def test_missing_record(self):self.corrupt(lambda r,c,a:r.pop())
    def test_duplicate_record(self):self.corrupt(lambda r,c,a:r.__setitem__(1,deepcopy(r[0])))
    def test_changed_economic_value(self):self.corrupt(lambda r,c,a:r[0]['valuation']['explanation'][0].update(detail='1.00 hypothetical points; allocations: github:101=1.00.'))
    def test_old_owner_as_current(self):self.corrupt(lambda r,c,a:next(x for x in r if x['status']=='corrected')['contributors'][0].update(id='github:101',handle='fixture-101'))
    def test_changed_balance(self):self.corrupt(lambda r,c,a:a['balances'].__setitem__('github:101',1))
    def test_expired_cut(self):self.corrupt(lambda r,c,a:c.update(expiresAt='2000-01-01T00:00:00Z'))
    def test_duplicate_movement(self):self.corrupt(lambda r,c,a:r[1]['evidence'].__setitem__(0,deepcopy(r[0]['evidence'][0])))
    def test_real_sequence_protocol(self):
        c=Control(self.path);self.assertFalse(c.poll());publish_file(self.path/'start.request','start\n');self.assertTrue(c.poll());c.announce(self.record());self.assertEqual(json.loads((self.path/'stage-1.json').read_text())['corrected'],4);self.assertFalse(c.poll());publish_file(self.path/'withdraw.request','withdraw\n');self.assertTrue(c.poll());c.announce({'stage':2,'status':'withdrawn','earned':False});publish_file(self.path/'finish.request','finish\n');self.assertTrue(c.poll());c.finish();self.assertEqual(json.loads((self.path/'finished.json').read_text()),{'status':'finished','stages':2,'earned':False})
    def test_premature_command(self):
        c=Control(self.path);publish_file(self.path/'withdraw.request','withdraw\n');with_error=lambda:c.poll()
        with self.assertRaisesRegex(ValueError,'Premature'):with_error()
    def test_wrong_command_and_no_overwrite(self):
        c=Control(self.path);publish_file(self.path/'start.request','finish\n')
        with self.assertRaisesRegex(ValueError,'Invalid'):c.poll()
        with self.assertRaises(FileExistsError):publish_file(self.path/'start.request','start\n')
    def test_nonprivate_and_symlink(self):
        self.path.chmod(0o755)
        with self.assertRaises(ValueError):Control(self.path)
        self.path.chmod(0o700);c=Control(self.path);p=self.path/'other';p.write_text('start\n');p.chmod(0o600);(self.path/'start.request').symlink_to(p)
        with self.assertRaises(OSError):c.poll()
if __name__=='__main__':unittest.main(verbosity=2)
