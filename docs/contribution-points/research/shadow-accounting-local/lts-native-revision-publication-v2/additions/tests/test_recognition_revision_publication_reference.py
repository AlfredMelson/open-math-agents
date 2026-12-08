"""Independent replay, current heads, and exact public history. Offline only."""
from copy import deepcopy
from pathlib import Path
import json,sys,unittest,subprocess,shutil,os
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts/recognition-expansion'))
import journal_reconcile as jr
from revision_publication import RevisionPublication,public_history
from test_recognition_revision_reference import reference_export

class NativeRevisionReference(unittest.TestCase):
 @classmethod
 def setUpClass(cls):
    cls.f=json.loads(subprocess.run([shutil.which('node'),str(ROOT/'tests/fixtures/recognition-revision-chain.mjs')],cwd=ROOT,env={'PATH':os.defpath},check=True,capture_output=True,text=True,timeout=90).stdout)
    cls.names=json.loads((ROOT/'lib/recognition/expansion/public-category-names.json').read_text())
 def scenario(self,n=4):
    f={**self.f,'revisions':self.f['revisions'][:n]};x=reference_export(f);p=RevisionPublication(f,[],lambda:x,{'github:101':'fixture-prover','github:202':'fixture-verifier'},self.names);p.committed=f['revisions'];return p,x
 def test_all_five_heads_exact(self):
    for n,amount in enumerate((1000,300,300,1000,0)):
      with self.subTest(n=n):
        p,x=self.scenario(n);rows,a=p.snapshot();self.assertEqual(len(rows),1);r=rows[0];self.assertEqual((r['valuation']['amountMinor'],a['totalMinor'],r['earned']),(amount,amount,False));self.assertEqual(r['valuation']['resultDigest'],x['movements'][-1]['valuation_digest']);self.assertEqual(r['status'],'recognized' if n==0 else 'corrected')
 def test_reversal_keeps_attribution_and_original_references(self):
    p,x=self.scenario();r=p.snapshot()[0][0];self.assertEqual(r['valuation']['band'],'reversed');self.assertEqual(r['valuation']['allocations'],[]);self.assertEqual([a['id'] for a in r['contributors']],['github:101','github:202']);self.assertEqual(len(r['evidence']),5);self.assertEqual(r['valuation']['explanation'][-2]['detail'],'0.00 hypothetical points; allocations: none.');self.assertEqual(r['evidence'][0]['id'],x['origins'][0]['movement_digest'])
 def test_ownership_change_preserves_historical_attribution(self):
    p,x=self.scenario(2);r=p.snapshot()[0][0];self.assertEqual(r['valuation']['allocations'],[{'contributorId':'github:101','amountMinor':300}]);self.assertEqual(len(r['contributors']),2);self.assertIn('github:202=5.00',r['valuation']['explanation'][0]['detail']);self.assertNotIn('github:202',r['valuation']['explanation'][-2]['detail'])
 def test_replay_rejects_changed_history(self):
    p,x=self.scenario();x['movements'][1]['payload']+=' ';self.assertRaises(jr.ReconciliationError,p.snapshot)
 def test_replay_rejects_missing_outbox(self):
    p,x=self.scenario();x['outbox'].pop();self.assertRaises(jr.ReconciliationError,p.snapshot)
 def test_unapproved_audience_rejected(self):
    p,x=self.scenario();del p.actors['github:202'];self.assertRaisesRegex(jr.ReconciliationError,'approved audience',p.snapshot)
 def test_staged_not_posted_cannot_publish(self):
    p,x=self.scenario(2);p.committed=self.f['revisions'][:3];self.assertRaisesRegex(jr.ReconciliationError,'census differs',p.snapshot)
 def test_callback_requires_full_census_and_exact_lineage(self):
    p,x=self.scenario();rows=[{**m,'movement_digest':m['digest'],'expiry_passed_at_recording':False} for m in x['movements']];cb=p(rows,{'base_generation':None});self.assertEqual(cb(rows[-1],jr.exact_json(rows[-1]['payload'])),0);self.assertRaises(jr.ReconciliationError,p,rows[:-1],{'base_generation':None});changed=deepcopy(rows[-1]);changed['previous_movement_digest']='0'*64;self.assertRaises(jr.ReconciliationError,cb,changed,jr.exact_json(changed['payload']))
 def test_actual_generic_publication_reconciler_accepts_exact_terminal_zero(self):
    import importlib.util
    source=ROOT/'scripts/recognition-qualification/reconcile.py'
    spec=importlib.util.spec_from_file_location('frozen_native_reconcile',source);native=importlib.util.module_from_spec(spec);spec.loader.exec_module(native)
    p,x=self.scenario();rows=[{**m,'movement_digest':m['digest'],'expiry_passed_at_recording':False} for m in x['movements']]
    policies={tuple(v[k] for k in ('policyId','policyRevision','policyDigest','ruleId')):jr.BANDS for v in [jr.exact_json(m['payload']) for m in rows]}
    result=native.reconcile(rows,policies,expansion_amount=p(rows,{'base_generation':None}))
    native.compare_projection(result,x['activity'],x['totals']);self.assertEqual((result['movementCount'],result['balances'],result['earned']),(5,{},False))
    self.assertRaises(native.ReconciliationError,native.reconcile,rows,policies,expansion_amount=lambda *_:1)
if __name__=='__main__':unittest.main(verbosity=2)
