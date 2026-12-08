"""Independent native staging oracle tests. No PostgreSQL or live site here."""
from copy import deepcopy
from pathlib import Path
import json,sys,unittest
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts/recognition-expansion'))
import journal_reconcile as jr
import ownership_native_staging as ns

D=lambda s:jr.digest(s)
NAMES=json.loads((ROOT/'lib/recognition/expansion/public-category-names.json').read_text())

def fixture():
    records=[];witnesses={};balances={};total=0
    for i,(p,prefix) in enumerate(ns.FAMILIES.items(),1):
        work=prefix+D(['fixture',i]);amount=700 if p.startswith('e01:') else 300
        rule={'expanded-recognition-shadow':'expansion-a02-v1','mathematical:verified-impact':'mathematical-verified-units-v1','e02:checking-efficiency':'E02-matched-cpu-v1','e01:marginal-shortening-shadow':'e01-marginal-cumulative-v1'}[p]
        if p.startswith('mathematical:'):
            witnesses[work]=ns.encode(['lts.mathematical-normalized-comparison.v1',D('scope'),'complete-proof','refutes-exact-claim',[],[]])
        def v(actors,stage):
            q,r=divmod(amount,len(actors));return {'amountMinor':amount,'band':'marginal' if amount==700 else 'substantive','policyRevision':'fixture-v1','policyDigest':D(['policy',i]),'evidenceDigest':D(['evidence',i,stage]),'resultDigest':D(['value',i,stage]),'ruleId':rule,'allocations':[{'beneficiaryId':a,'minor':q+(j<r)} for j,a in enumerate(actors)]}
        prior=v(['github:101'],0);current=v(['github:202','github:303'],1);md=D(['movement',i,0]);nm=D(['movement',i,1]);history=[{'movementDigest':md,'previousMovementDigest':None,'revisionDigest':None,'valuation':prior},{'movementDigest':nm,'previousMovementDigest':md,'revisionDigest':D(['revision',i]),'valuation':current}]
        records.append({'workId':work,'purposeId':p,'targetId':'fixture-target','sourceCutDigest':D('source cut'),'effectDigest':D(['effect',i]),'sourceDigest':D(['source',i]),'capturedAt':'2026-12-07T10:00:00Z','status':'corrected','current':current,'history':history,'earned':False})
        for a in current['allocations']:balances[a['beneficiaryId']]=balances.get(a['beneficiaryId'],0)+a['minor']
        total+=amount
    records.sort(key=lambda r:r['workId'])
    return {'schema':'lts.recognition.ownership-read-rehearsal.v1','activeCut':D('cut'),'journalDigest':D('checkpoint'),'records':records,'balances':balances,'totalMinor':total,'earned':False,'publicationAuthorized':False},witnesses

class NativeStageReference(unittest.TestCase):
    def setUp(self):self.snapshot,self.witnesses=fixture();self.expected=ns.native_records(self.snapshot,NAMES,self.witnesses)
    def build(self):return ns.native_records(self.snapshot,NAMES,self.witnesses)
    def reject(self,fn,reason):
        fn(self.snapshot)
        with self.assertRaisesRegex(ValueError,reason):self.build()
    def test_exact_families(self):
        self.assertEqual((len(self.expected['records']),self.expected['corrected'],self.expected['totalMinor']),(4,4,1600));self.assertFalse(self.expected['publicationAuthorized']);self.assertFalse(self.expected['earned']);self.assertEqual({r['category']['id'] for r in self.expected['records']},{'A01','A02','E01','E02'})
    def test_current_ownership_not_historical(self):
        for r in self.expected['records']:
            self.assertEqual([x['id'] for x in r['contributors']],['github:202','github:303']);self.assertIn('github:101=',r['valuation']['explanation'][0]['detail']);self.assertNotIn('github:101=',r['valuation']['explanation'][1]['detail']);self.assertEqual(len(r['evidence']),2)
        self.assertEqual(json.loads(self.expected['audience']),['github:101','github:202','github:303'])
    def test_scope_hash_binds_payload_and_audience(self):
        p=self.expected;self.assertEqual(p['manifest'],jr.hash_text(p['payload']));self.assertEqual(p['scope'],jr.hash_text('local-shadow-publication:'+p['manifest']+':'+p['policy']+':'+p['audience']));self.assertEqual(self.build(),p)
    def test_math_disproof_category(self):
        self.assertEqual(next(r['category'] for r in self.expected['records'] if r['id'].startswith('mathematical:')),{'id':'A01','title':'Complete disproof'})
    def test_missing_math_witness(self):
        self.witnesses.clear()
        with self.assertRaisesRegex(ValueError,'witness census'):self.build()
    def test_extra_math_witness(self):
        self.witnesses['wrong']='[]'
        with self.assertRaisesRegex(ValueError,'witness census'):self.build()
    def test_changed_math_route(self):
        w=next(iter(self.witnesses));c=json.loads(self.witnesses[w]);c[2]='partial-result';self.witnesses[w]=ns.encode(c)
        with self.assertRaisesRegex(ValueError,'route differs'):self.build()
    def test_earned_private_snapshot_rejected(self):self.reject(lambda s:s.update(earned=True),'private synthetic')
    def test_release_flag_rejected(self):self.reject(lambda s:s.update(publicationAuthorized=True),'private synthetic')
    def test_missing_record_rejected(self):
        # Drop a non-E02 work but retain the independent total and balances.
        self.reject(lambda s:s['records'].pop(next(i for i,r in enumerate(s['records']) if r['purposeId']=='expanded-recognition-shadow')),'conserve')
    def test_duplicate_work_rejected(self):self.reject(lambda s:s['records'].insert(0,s['records'][0]),'unordered snapshot')
    def test_changed_head_rejected(self):self.reject(lambda s:s['records'][0].update(current=deepcopy(s['records'][0]['history'][0]['valuation'])),'history head')
    def test_wrong_parent_rejected(self):self.reject(lambda s:s['records'][0]['history'][1].update(previousMovementDigest=D('wrong')),'lineage')
    def test_economic_revision_rejected(self):
        def change(s):
            r=s['records'][0];v=r['current'];v['amountMinor']+=2
            for a in v['allocations']:a['minor']+=1
        self.reject(change,'ownership-only')
    def test_forged_current_candidate_rejected(self):
        bad=deepcopy(self.expected['records']);bad[0]['contributors'][0].update(id='github:101',handle='fixture-101')
        with self.assertRaisesRegex(ValueError,'exact journal projection'):ns.verify_records(bad,self.expected['records'])
    def test_forged_history_candidate_rejected(self):
        bad=deepcopy(self.expected['records']);bad[0]['valuation']['explanation'][0]['detail']='Forged history'
        with self.assertRaisesRegex(ValueError,'exact journal projection'):ns.verify_records(bad,self.expected['records'])
    def test_forged_title_candidate_rejected(self):
        bad=deepcopy(self.expected['records']);bad[0]['category']['title']='Forged title'
        with self.assertRaisesRegex(ValueError,'exact journal projection'):ns.verify_records(bad,self.expected['records'])
    def test_stale_status_candidate_rejected(self):
        bad=deepcopy(self.expected['records']);bad[0]['status']='recognized'
        with self.assertRaisesRegex(ValueError,'exact journal projection'):ns.verify_records(bad,self.expected['records'])
    def test_mutated_balance_rejected(self):self.reject(lambda s:s['balances'].update({'github:101':1}),'conserve')
    def test_migration_retains_publication_fence(self):
        sql=(ROOT/'supabase/pending-review/058_recognition_ownership_native_staging.sql').read_text();self.assertIn('#variable_conflict error',sql);self.assertIn('ownership_read_rehearsal(p_cut,p_checkpoint)',sql);self.assertIn('return stage(p_scope,p_policy,p_audience,p_payload)',sql);self.assertNotIn('drop trigger',sql.lower());self.assertNotIn('drop constraint',sql.lower());self.assertNotIn('grant execute',sql.lower());self.assertNotIn('publish_cut(',sql.lower())

if __name__=='__main__':unittest.main(verbosity=2)
