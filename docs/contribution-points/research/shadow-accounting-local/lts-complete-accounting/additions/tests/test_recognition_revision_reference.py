"""Independent offline replay. These are not database tests."""
from copy import deepcopy
from pathlib import Path
import json,os,shutil,subprocess,sys,unittest
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts/recognition-expansion'))
import revision_reconcile as rr
import journal_reconcile as jr

def reference_export(f):
    rs=rr.verify_revisions(f['bundle'],f['revisions'],f['originalMovement']);v=f['original'];vd=f['originalVD'];e=jr.verify_bundle(f['bundle'])['entries'][vd]
    rows=[{'valuation':v,'valuationDigest':vd,'movement':f['originalMovement'],'payload':jr.canonical(v),'event':'fixture:overlap-'+vd,'accountingDigest':e['accountingReceiptDigest'],'previous':None},*rs]
    origin={'achievement_digest':v['achievementDigest'],'work_id':v['workId'],'valuation_digest':vd,'movement_digest':f['originalMovement']};x={'movements':[],'outbox':[],'origins':[origin],'units':[{'unit_digest':u,'achievement_digest':v['achievementDigest']} for u in v['newUnits']],'activity':[],'totals':[]};previous={};all_actors=set()
    for seq,r in enumerate(rows,1):
        a={'id':r['event'],'valuation_digest':r['valuationDigest'],'evidence_digest':r['accountingDigest'],'previous_movement_digest':r['previous'],'coverage':'complete','overlap':'clear','expires_at':'2099-01-01T00:00:00Z'}
        x['movements'].append({'sequence':seq,'digest':r['movement'],'valuation_digest':r['valuationDigest'],'payload':r['payload'],'work_id':v['workId'],'purpose_id':v['purposeId'],'authorization_id':r['event'],'authorization':a,'previous_movement_digest':r['previous'],'scorer_previous':r['previous']})
        x['outbox'].append({'movement_digest':r['movement'],'movement_sequence':seq,'recorded_at':'2026-12-07T00:00:00Z','projected_at':'2026-12-07T00:00:01Z'});shares={s['beneficiaryId']:s['minor'] for s in r['valuation']['allocations']};all_actors.update(shares)
        for actor in sorted(set(previous)|set(shares)):
            delta=shares.get(actor,0)-previous.get(actor,0)
            if delta:x['activity'].append({'movement_sequence':seq,'beneficiary_id':actor,'delta_minor':delta})
        previous=shares
    x['totals']=[{'beneficiary_id':a,'amount_minor':previous.get(a,0)} for a in sorted(all_actors)];return x

class RevisionReference(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.f=json.loads(subprocess.run([shutil.which('node'),str(ROOT/'tests/fixtures/recognition-revision-chain.mjs')],cwd=ROOT,env={'PATH':os.defpath},check=True,capture_output=True,text=True,timeout=90).stdout)
    def audit(self,export=None,f=None):
        f=f or self.f;return rr.audit_movements(f['bundle'],f['revisions'],f['originalMovement'],export if export is not None else reference_export(f))
    def test_exact_amount_chain_and_conservation(self):
        f=self.f;r=rr.verify_revisions(f['bundle'],f['revisions'],f['originalMovement']);self.assertEqual([x['valuation']['amountMinor'] for x in r],[300,300,1000,0]);a=self.audit();self.assertEqual((a['movements'],a['origins'],a['units'],a['totalMinor'],a['earned']),(5,1,3,0,False))
    def test_reserved_units_remain_after_zero(self):
        x=reference_export(self.f);x['units'].pop();self.assertRaisesRegex(jr.ReconciliationError,'unit reservation lost',self.audit,x)
    def test_origin_cannot_be_removed(self):
        x=reference_export(self.f);x['origins'].clear();self.assertRaisesRegex(jr.ReconciliationError,'origin reservation lost',self.audit,x)
    def test_changed_valuation_wire(self):
        x=reference_export(self.f);x['movements'][1]['payload']+=' ';self.assertRaisesRegex(jr.ReconciliationError,'exact valuation',self.audit,x)
    def test_omitted_movement_or_outbox(self):
        x=reference_export(self.f);x['outbox'].pop();self.assertRaisesRegex(jr.ReconciliationError,'census differs',self.audit,x)
    def test_changed_predecessor(self):
        x=reference_export(self.f);x['movements'][2]['previous_movement_digest']='0'*64;self.assertRaisesRegex(jr.ReconciliationError,'predecessor',self.audit,x)
    def test_expired_authorization(self):
        x=reference_export(self.f);x['movements'][1]['authorization']['expires_at']='2026-12-06T00:00:00Z';self.assertRaisesRegex(jr.ReconciliationError,'expiry',self.audit,x)
    def test_allocation_delta_tampered(self):
        x=reference_export(self.f);x['activity'][1]['delta_minor']+=1;self.assertRaisesRegex(jr.ReconciliationError,'activity',self.audit,x)
    def test_reverse_invalidity_tampered_even_if_wire_rehashed(self):
        f=deepcopy(self.f);r=f['revisions'][-1];d=jr.exact_json(r['wire']);d['invalidation']['body']['conclusion']='unresolved';r['wire']=jr.canonical(d);r['digest']=jr.hash_text(r['wire']);self.assertRaisesRegex(jr.ReconciliationError,'invalidity witness',rr.verify_revisions,f['bundle'],f['revisions'],f['originalMovement'])
    def test_signed_decision_value_not_arbitrary(self):
        f=deepcopy(self.f);r=f['revisions'][0];d=jr.exact_json(r['wire']);d['valuation']['amountMinor']=1000;r['wire']=jr.canonical(d);r['digest']=jr.hash_text(r['wire']);self.assertRaisesRegex(jr.ReconciliationError,'recomputed revision',rr.verify_revisions,f['bundle'],f['revisions'],f['originalMovement'])
if __name__=='__main__':unittest.main(verbosity=2)
