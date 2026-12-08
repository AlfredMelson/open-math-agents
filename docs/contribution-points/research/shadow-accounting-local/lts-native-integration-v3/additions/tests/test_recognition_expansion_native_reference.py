"""Independent mixed-publication and native-record reference controls.
Synthetic SQL exports are reference fixtures, not a PostgreSQL result.
"""
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import sys
import subprocess
import tempfile
import unittest
from collections import Counter

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts/recognition-expansion'))
import native_publication as native
import journal_reconcile as jr

def load(name,path):
    s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
ref=load('expansion_reference',ROOT/'tests/test_recognition_expansion_journal_reference.py')
ind=load('frozen_reconcile_extended',ROOT/'scripts/recognition-qualification/reconcile.py')

def source(row):
    return {'sequence':row['sequence'],'movement_digest':row['movementDigest'],'work_id':row['workId'],'purpose_id':row['purposeId'],
        'previous_movement_digest':row['previousMovementDigest'],'valuation_digest':row['valuationDigest'],'payload':row['payload'],
        'scorer_previous':row['scorerPrevious'],'authorization':row['authorization'],'expiry_passed_at_recording':False,'member_of_delta':True}

class MixedNativeReference(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bundle=ref.fixture('native');cls.cover=jr.coverage_input();cls.verified=jr.verify_bundle(cls.bundle)
        cls.names=json.loads((ROOT/'lib/recognition/expansion/public-category-names.json').read_text())
        cls.records=native.make_records(cls.verified,'2026-03-08T11:59:00Z',cls.names)
        cls.export,cls.retained=ref.model_export([(cls.bundle,cls.cover)])
        cls.rows=[source(r) for r in cls.export['movements']]
        cls.policies={(v['policyId'],v['policyRevision'],v['policyDigest'],v['ruleId']):jr.BANDS for v in (x['valuation'] for x in cls.verified['entries'].values())}
        cls.callback=native.MixedExpansionReconciler(lambda:cls.export,cls.retained,[],{},[])
    def test_native_fixtures_use_real_processor_outcomes_and_exact_names(self):
        self.assertEqual(len(self.records),45);self.assertEqual({r['category']['id'] for r in self.records},jr.CATEGORIES)
        self.assertTrue(all(r['targetId']=='fixture-interval-cover' and r['earned'] is False for r in self.records))
        self.assertEqual(sum(r['valuation']['amountMinor'] for r in self.records),13500)
        self.assertTrue(all({x['id'] for x in r['contributors']}==set(native.ACTORS) for r in self.records))
    def test_original_reconciler_extended_for_exact_expansion(self):
        callback=self.callback(self.rows,{'base_generation':None})
        actual=ind.reconcile(self.rows,self.policies,expansion_amount=callback)
        self.assertEqual(actual['movementCount'],45)
        self.assertEqual(actual['balances'],{actor:6750 for actor in native.ACTORS})
        ind.compare_projection(actual,self.export['activity'],self.export['totals'])
    def test_mixed_opening_and_expansion_replay(self):
        # One independent incumbent plus the 45 real synthetic processor
        # results, not a PostgreSQL export. Use exact old entitlement IDs.
        work='e02:'+jr.digest('incumbent-work');purpose='e02:checking-efficiency'
        old={'workId':work,'purposeId':purpose,'policyId':'fixture-old','policyRevision':'old-1',
             'policyDigest':jr.digest('old-policy'),'evidenceDigest':jr.digest('old-evidence'),
             'ruleId':'E02-matched-cpu-v1','band':'substantive','amountMinor':300,
             'allocations':[{'beneficiaryId':actor,'entitlementId':jr.digest([work,purpose,actor]),'minor':150}
                            for actor in sorted(native.ACTORS)]}
        payload=jr.canonical(old);digest=jr.hash_text(payload)
        auth={'id':'fixture:old:opening','valuation_digest':digest,'evidence_digest':jr.digest('old-accounting'),
              'coverage':'complete','overlap':'clear','previous_movement_digest':None,'expires_at':'2099-01-01T00:00:00+00:00'}
        movement=jr.hash_text(json.dumps(['automated-shadow-v1',auth['id'],digest,None]))
        census=[{'sourceKind':'automated','sourceId':movement,'sourceDigest':jr.digest('old-lineage')}]
        committed=[{'digest':movement,'workId':work,'purposeId':purpose,'valuationDigest':digest,'payload':payload}]
        benchmark={'writes':[{'payload':payload,'digest':digest,'semanticBinding':{'sourceBody':{
            'baselineArtifactSha256':jr.digest('old-baseline'),'candidateArtifactSha256':jr.digest('old-candidate')}}}]}
        bindings=native.normalized_opening(census,committed,benchmark,{'writes':[]})
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/'prior.json';path.write_text(jr.canonical([x['prior'] for x in bindings]))
            bundle=ref.fixture('native',path)
        coverage=jr.coverage_input(incumbents=bindings)
        export,retained=ref.model_export([(bundle,coverage)])
        export['incumbents']=census
        for row in export['movements']:
            row['sequence']+=1;row['outbox']['movement_sequence']+=1
        for row in export['activity']:row['movement_sequence']+=1
        for row in export['totals']:row['amount_minor']+=150
        old_row={'sequence':1,'movement_digest':movement,'work_id':work,'purpose_id':purpose,
                 'previous_movement_digest':None,'valuation_digest':digest,'payload':payload,
                 'scorer_previous':None,'authorization':auth,'expiry_passed_at_recording':False,'member_of_delta':True}
        sources=[old_row]+[source(row) for row in export['movements']]
        validator=native.MixedExpansionReconciler(lambda:export,retained,census,{a:150 for a in native.ACTORS},committed)
        policies={(v['policyId'],v['policyRevision'],v['policyDigest'],v['ruleId']):jr.BANDS
                  for v in (x['valuation'] for x in jr.verify_bundle(bundle)['entries'].values())}
        policies[tuple(old[k] for k in ('policyId','policyRevision','policyDigest','ruleId'))]=jr.BANDS
        actual=ind.reconcile(sources,policies,expansion_amount=validator(sources,{'base_generation':None}))
        self.assertEqual(actual['movementCount'],46)
        self.assertEqual(actual['balances'],{a:6900 for a in native.ACTORS})
        activity=export['activity']+[{'movement_sequence':1,'beneficiary_id':a,'delta_minor':150} for a in native.ACTORS]
        ind.compare_projection(actual,activity,export['totals'])
        with self.assertRaises(jr.ReconciliationError):validator(sources[1:],{'base_generation':None})

    def test_native_admission_and_shortening_from_actual_processor_input(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/'prior.json';path.write_text('[]')
            audit_path=Path(tmp)/'admission.json'
            bundle=json.loads(subprocess.run(['node',str(ROOT/'tests/fixtures/recognition-expansion-journal.mjs'),'native',str(path),str(audit_path)],
                cwd=ROOT,check=True,capture_output=True,text=True,timeout=60).stdout)
            audit=json.loads(audit_path.read_text())
        verified=jr.verify_bundle(bundle);self.assertEqual(verified['total'],13500)
        checked=native.verify_native_admission_audit(bundle,verified,audit)
        self.assertEqual(len(checked[0]),45)
        self.assertEqual(checked[1],{'baselineChars':1118,'candidateChars':878,'savedChars':240})
        records=native.make_records(verified,'2026-03-08T11:59:00Z',self.names,checked)
        self.assertEqual(len(records),45)
        self.assertTrue(all(any(x['label']=='Submission priority' for x in r['valuation']['explanation']) for r in records))
        row=next(r for r in records if r['category']['id']=='E01')
        self.assertEqual(row['valuation']['amountMinor'],300)
        self.assertTrue(any(x['label']=='Normalized proof length' and '1118 to 878' in x['detail'] for x in row['valuation']['explanation']))
        self.admission_bundle=bundle

    def test_changed_admission_or_proof_bytes_refused_before_native_publication(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/'prior.json';path.write_text('[]')
            audit_path=Path(tmp)/'admission.json'
            bundle=json.loads(subprocess.run(['node',str(ROOT/'tests/fixtures/recognition-expansion-journal.mjs'),'native',str(path),str(audit_path)],
                cwd=ROOT,check=True,capture_output=True,text=True,timeout=60).stdout)
            audit=json.loads(audit_path.read_text())
        verified=jr.verify_bundle(bundle)
        for field in ('admittedFrom','artifactDigest','policyDigest','verificationDigests'):
            changed=deepcopy(audit);changed['rows'][0]['selection'][field]=None
            with self.assertRaises(jr.ReconciliationError):native.verify_native_admission_audit(bundle,verified,changed)
        changed=deepcopy(audit);changed['shortening']['candidateText']+=' -- forged source bytes'
        with self.assertRaises(jr.ReconciliationError):native.verify_native_admission_audit(bundle,verified,changed)

    def test_callback_required(self):
        with self.assertRaises(ind.ReconciliationError):ind.reconcile(self.rows,self.policies)
    def test_missing_movement_refuses_initial_certificate(self):
        with self.assertRaises(jr.ReconciliationError):self.callback(self.rows[:-1],{'base_generation':None})
    def test_changed_authorization_or_payload_refused(self):
        for field in ('payload','authorization','work_id','sequence'):
            with self.subTest(field=field):
                rows=deepcopy(self.rows);rows[0][field]=None
                with self.assertRaises((jr.ReconciliationError,TypeError)):self.callback(rows,{'base_generation':None})
    def test_corrupted_projection_refused(self):
        ex=deepcopy(self.export);ex['totals'][0]['amount_minor']+=1
        with self.assertRaises(jr.ReconciliationError):native.MixedExpansionReconciler(lambda:ex,self.retained,[],{},[])(self.rows,{'base_generation':None})
    def test_withdrawn_cut_refused(self):
        ex=deepcopy(self.export);ex['activeCut']=None
        with self.assertRaises(jr.ReconciliationError):native.MixedExpansionReconciler(lambda:ex,self.retained,[],{},[])(self.rows,{'base_generation':None})
    def test_frozen_opening_fixture_mapping_is_exact_and_unique(self):
        v={'workId':'e02:'+jr.digest('old'),'purposeId':'e02:checking-efficiency','amountMinor':300};payload=json.dumps(v);d=jr.hash_text(payload);m=jr.digest('movement')
        b={'writes':[{'payload':payload,'digest':d,'semanticBinding':{'sourceBody':{'baselineArtifactSha256':jr.digest('baseline'),'candidateArtifactSha256':jr.digest('candidate')}}}]}
        census=[{'sourceKind':'automated','sourceId':m,'sourceDigest':jr.digest('original-lineage')}]
        committed=[{'digest':m,'valuationDigest':d,'payload':payload,'workId':v['workId'],'purposeId':v['purposeId']}]
        got=native.normalized_opening(census,committed,b,{'writes':[]});self.assertEqual(got[0]['prior']['workId'],v['workId'])
        with self.assertRaises(jr.ReconciliationError):native.normalized_opening([],committed,b,{'writes':[]})
        committed[0]['payload']='changed'
        with self.assertRaises(jr.ReconciliationError):native.normalized_opening(census,committed,b,{'writes':[]})

if __name__=='__main__':unittest.main(verbosity=2)
