"""Independent cross-cut replay controls, using prior marginal fixture bytes.
This fixture tests replay/continuity arithmetic; it is not PostgreSQL execution.
"""
from copy import deepcopy
import json,sys,unittest,os,shutil,subprocess,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'scripts/recognition-expansion'))
import journal_reconcile as jr
import unified_reconcile as ur
import rotating_reconcile as rr
from test_recognition_unified_reference import fixture,reference_export,repack

class RotatingReference(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw=fixture([800,600]); cls.positive=ur.marginal(raw['marginal']);cls.expected,cls.export=reference_export(raw['unified'],cls.positive)
        # Partition the exact two retained scorer inputs into two synthetic
        # consecutive cut commitments to exercise replay, not marginal admission.
        doc=jr.exact_json(raw['unified']['wire']); first,second=cls.export['movements']
        entries={r['valuationDigest']:r for r in doc['entries']}
        a={**doc,'entries':[entries[first['valuation_digest']]]};b={**doc,'expansionCutDigest':jr.digest('next expansion'),'entries':[entries[second['valuation_digest']]]}
        cls.cuts=[repack(a),repack(b)];cls.export['active_cut']=cls.cuts[-1]['digest'];cls.export['rotation_links']=[{'parent_cut':cls.cuts[0]['digest'],'successor_cut':cls.cuts[1]['digest'],'expansion_successor':b['expansionCutDigest'],'opening_count':1,'opening_tail':first['digest'],'opening_digest':jr.digest('opening checkpoint')}]
    def run_replay(self,x=None,cuts=None,expected=None):return rr.verify_rotating(cuts or self.cuts,expected or self.expected,self.export if x is None else x)
    def test_exact_rotation_replay(self):self.assertEqual(self.run_replay(),{'cuts':2,'movements':2,'origins':2,'totalMinor':1000,'balances':{'github:101':500,'github:202':500},'earned':False})
    def test_missing_origin_or_unit_or_outbox(self):
        for k in ('origins','units','outbox','activity'):
            x=deepcopy(self.export);x[k].pop()
            with self.assertRaises(jr.ReconciliationError):self.run_replay(x)
    def test_wrong_parent_or_opening_tail_or_count(self):
        for k in ('parent_cut','opening_tail','opening_count','successor_cut','expansion_successor'):
            x=deepcopy(self.export);x['rotation_links'][0][k]='0'*64
            with self.assertRaises(jr.ReconciliationError):self.run_replay(x)
    def test_retired_cut_not_current(self):
        x=deepcopy(self.export);x['active_cut']=self.cuts[0]['digest']
        with self.assertRaises(jr.ReconciliationError):self.run_replay(x)
    def test_duplicate_candidate_in_successor(self):
        d=jr.exact_json(self.cuts[1]['wire']);d['entries']+=jr.exact_json(self.cuts[0]['wire'])['entries']
        with self.assertRaises(jr.ReconciliationError):self.run_replay(cuts=[self.cuts[0],repack(d)])
    def test_movement_order_cannot_cross_retired_cut(self):
        with self.assertRaises(jr.ReconciliationError):self.run_replay(cuts=self.cuts[::-1])
    def test_hypothetical_balances_conserve(self):
        x=deepcopy(self.export);x['totals'][0]['amount_minor']+=1
        with self.assertRaises(jr.ReconciliationError):self.run_replay(x)
    def test_correction_cannot_use_unbound_predecessor(self):
        x=deepcopy(self.export);x['movements'][1]['previous_movement_digest']=x['movements'][0]['digest']
        with self.assertRaises(jr.ReconciliationError):self.run_replay(x)
    def test_completed_empty_successor_retains_prior_awards(self):
        doc=jr.exact_json(self.cuts[-1]['wire']);doc['entries']=[];doc['expansionCutDigest']=jr.digest('held only expansion');empty=repack(doc);x=deepcopy(self.export);x['active_cut']=empty['digest'];x['rotation_links'].append({'parent_cut':self.cuts[-1]['digest'],'successor_cut':empty['digest'],'expansion_successor':doc['expansionCutDigest'],'opening_count':2,'opening_tail':x['movements'][-1]['digest'],'opening_digest':jr.digest('opening checkpoint 2')})
        self.assertEqual(self.run_replay(x,[*self.cuts,empty])['totalMinor'],1000)

class ActualReceiptFixtures(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.node=shutil.which('node')
        if not cls.node:raise RuntimeError('Node required')
        def make(mode,prior):
            with tempfile.TemporaryDirectory(prefix='rotating-ref-') as td:
                path=Path(td)/'prior.json';path.write_text(jr.canonical(prior))
                b=json.loads(subprocess.run([cls.node,str(ROOT/'tests/fixtures/recognition-rotation-journal.mjs'),mode,str(path)],cwd=ROOT,env={'PATH':os.defpath},check=True,capture_output=True,text=True,timeout=60).stdout)
                return b,jr.verify_bundle(b)
        cls.first,cls.f=make('first',[]);v=next(iter(cls.f['entries'].values()))['valuation'];prior=[jr.prior_for(v)]
        cls.second,cls.s=make('second',prior);cls.alias,cls.a=make('late-alias',prior);cls.correction,cls.c=make('correction',[])
    def test_distinct_later_receipt_and_alias_disposition(self):
        self.assertEqual(len(self.f['entries']),1);self.assertEqual(len(self.s['entries']),1);self.assertEqual(len(self.a['entries']),0)
        a=next(iter(self.f['entries'].values()))['valuation'];b=next(iter(self.s['entries'].values()))['valuation']
        self.assertNotEqual(a['workId'],b['workId']);self.assertNotEqual(a['achievementDigest'],b['achievementDigest']);self.assertFalse(set(a['newUnits'])&set(b['newUnits']))
        self.assertEqual((a['amountMinor'],b['amountMinor']),(300,300));self.assertEqual(self.s['prior'][a['workId']],jr.prior_for(a))
    def test_ownership_correction_retains_exact_submission_and_economic_core(self):
        a=next(iter(self.f['entries'].values()))['valuation'];b=next(iter(self.c['entries'].values()))['valuation']
        core=lambda x:{k:v for k,v in x.items() if k not in ('allocations','evidenceDigest')}
        self.assertEqual(core(a),core(b));self.assertNotEqual(a['evidenceDigest'],b['evidenceDigest'])
        self.assertEqual([(x['beneficiaryId'],x['minor']) for x in b['allocations']],[('github:101',300)])
        out=lambda x:jr.exact_json(x['wire'])['packets'][0]['packet']['outcome']['body']
        self.assertEqual(out(self.first),out(self.correction))
    def test_independent_replay_of_actual_receipt_ownership_change(self):
        def build(bundle,checked):
            e=next(iter(checked['entries'].values()));v=e['valuation'];p=jr.exact_json(bundle['wire'])['packets'][0]['packet'];o=p['outcome']['body']
            d={'workId':v['workId'],'purposeId':v['purposeId'],'valuationDigest':e['valuationDigest'],'accountingDigest':e['accountingReceiptDigest'],'policyDigest':v['policyDigest'],
              'effectDigest':v['achievementDigest'],'units':v['newUnits'],'sourceDigest':jr.fact(p['outcome'],'expansion-outcome'),'artifactDigest':o['candidateArtifactDigest'],'claimDigest':o['claimDigest'],
              'targetId':e['targetId'],'actorId':o['observedActors'][0],'ordinal':o['eventOrdinal'],'verificationDigest':o['verificationDigest']}
            with tempfile.TemporaryDirectory(prefix='rotating-descriptor-') as td:
                path=Path(td)/'d.json';path.write_text(jr.canonical({'descriptors':[d],'expansionCutDigest':bundle['digest']}))
                c=json.loads(subprocess.run([self.node,str(ROOT/'tests/fixtures/recognition-unified-cut-fixture.mjs'),str(path)],cwd=ROOT,env={'PATH':os.defpath},check=True,capture_output=True,text=True,timeout=60).stdout)
            return c,e
        first,a=build(self.first,self.f);second,b=build(self.correction,self.c)
        expected,x=reference_export(first,{a['valuationDigest']:{'valuation':a['valuation'],'accountingDigest':a['accountingReceiptDigest']}})
        parent=x['movements'][0]['digest'];vd=b['valuationDigest'];raw=jr.canonical(b['valuation']);auth='fixture:correction';md=jr.hash_text(json.dumps(['automated-shadow-v1',auth,vd,parent]));expected[vd]={'payload':raw,'accountingDigest':b['accountingReceiptDigest'],'predecessor':parent}
        x['movements'].append({'sequence':2,'digest':md,'valuation_digest':vd,'payload':raw,'previous_movement_digest':parent,'scorer_previous':parent,'work_id':b['valuation']['workId'],'purpose_id':b['valuation']['purposeId'],'authorization':{'id':auth,'valuation_digest':vd,'evidence_digest':b['accountingReceiptDigest'],'coverage':'complete','overlap':'clear','previous_movement_digest':parent,'expires_at':'2099-01-01T00:00:00Z'}})
        x['outbox'].append({'movement_sequence':2,'movement_digest':md,'recorded_at':'2026-01-01T00:00:00Z','projected_at':'2026-01-01T00:00:01Z'});x['activity'] += [{'movement_sequence':2,'beneficiary_id':'github:101','delta_minor':150},{'movement_sequence':2,'beneficiary_id':'github:202','delta_minor':-150}];x['totals']=[{'beneficiary_id':'github:101','amount_minor':300}]
        x['rotation_links']=[{'parent_cut':first['digest'],'successor_cut':second['digest'],'expansion_successor':self.correction['digest'],'opening_count':1,'opening_tail':parent,'opening_digest':jr.digest('retained opening')}];x['active_cut']=second['digest']
        result=rr.verify_rotating([first,second],expected,x);self.assertEqual((result['origins'],result['movements'],result['totalMinor'],result['balances']),(1,2,300,{'github:101':300}))


class RetainedIncumbentWires(unittest.TestCase):
    """Simulated mixed export using the frozen scorer's exact insertion order.

    This is a serializer regression, not execution of incumbent evaluators or SQL.
    """
    @classmethod
    def setUpClass(cls):
        # Obtain two real expansion fixture decisions from the offline processor.
        ActualReceiptFixtures.setUpClass()
        fixture_rows=ActualReceiptFixtures
        first_value=next(iter(fixture_rows.f['entries'].values()))
        second_value=next(iter(fixture_rows.s['entries'].values()))
        cls.raws={}; entries=[]; positive={}
        def add(value, raw, accounting, effect, units):
            vd=jr.hash_text(raw);cls.raws[vd]=raw
            entries.append({'workId':value['workId'],'purposeId':value['purposeId'],'policyDigest':value['policyDigest'],
              'valuationDigest':vd,'accountingDigest':accounting,'effectDigest':effect,'units':units})
            positive[vd]={'valuation':value,'accountingDigest':accounting}
        for name,band,amount in [('efficiency','substantive',300),('proof','major',2000),('disproof','exceptional',2730),('partial','substantive',300),('lemma','substantive',300),('transfer','substantive',300)]:
            e02=name=='efficiency';purpose='e02:checking-efficiency' if e02 else 'mathematical:verified-impact'
            work=('e02:' if e02 else 'mathematical:')+jr.digest(['incumbent fixture work',name]);policy=jr.digest(['incumbent fixture policy',name]);actors=['github:101','github:202']
            # evaluate.mjs and mathematical-effects.mjs construct these fields in this order.
            value={'policyId':'lts-contribution-scoring-automated' if e02 else 'lts-mathematical-valuation',
              'policyRevision':'fixture-old-1','policyDigest':policy,'evidenceDigest':jr.digest(['incumbent evidence',name]),
              'ruleId':'E02-matched-cpu-v1' if e02 else 'mathematical-verified-units-v1','workId':work,'purposeId':purpose,
              'band':band,'amountMinor':amount,'allocations':[{'beneficiaryId':a,'entitlementId':jr.digest([work,purpose,a]),'minor':amount//2} for a in actors]}
            raw=json.dumps(value,ensure_ascii=False,separators=(',',':'));assert raw!=jr.canonical(value)
            add(value,raw,jr.digest(['incumbent accounting',name]),jr.digest(['incumbent effect',name]),[jr.digest(['incumbent unit',name])])
        for r in (first_value,second_value):
            v=r['valuation'];add(v,jr.canonical(v),r['accountingReceiptDigest'],v['achievementDigest'],v['newUnits'])
        first={'schema':'lts.recognition.unified-cut.v1','mode':'synthetic-shadow-only','earned':False,
               'expansionCutDigest':fixture_rows.first['digest'],'marginalCutDigest':None,'entries':entries[:-1]}
        second={**first,'expansionCutDigest':fixture_rows.second['digest'],'entries':entries[-1:]}
        cls.cuts=[repack(first),repack(second)]
        cls.expected,cls.export=reference_export(repack({**first,'entries':entries}),positive)
        # Retain exact frozen-writer bytes in both independent input and export.
        for row in cls.export['movements']:
            vd=row['valuation_digest'];row['payload']=cls.expected[vd]['payload']=cls.raws[vd]
        cls.export['active_cut']=cls.cuts[-1]['digest'];cls.export['rotation_links']=[{
            'parent_cut':cls.cuts[0]['digest'],'successor_cut':cls.cuts[1]['digest'],'expansion_successor':second['expansionCutDigest'],
            'opening_count':7,'opening_tail':cls.export['movements'][6]['digest'],'opening_digest':jr.digest('mixed opening checkpoint')}]
    def test_mixed_incumbent_wires_survive_rotation(self):
        a=rr.verify_rotating(self.cuts,self.expected,self.export)
        self.assertEqual((a['cuts'],a['movements'],a['origins'],a['totalMinor']),(2,8,8,6530))
        self.assertEqual(a['balances'],{'github:101':3265,'github:202':3265})
    def test_reordered_or_reformatted_export_is_not_the_original(self):
        for index in range(6):
            x=deepcopy(self.export);r=x['movements'][index];r['payload']=jr.canonical(json.loads(r['payload']))
            with self.assertRaises(jr.ReconciliationError):rr.verify_rotating(self.cuts,self.expected,x)
    def test_changed_retained_bytes_even_if_export_agrees(self):
        x=deepcopy(self.export);expected=deepcopy(self.expected);r=x['movements'][0];r['payload']+=' ';expected[r['valuation_digest']]['payload']=r['payload']
        with self.assertRaises(jr.ReconciliationError):rr.verify_rotating(self.cuts,expected,x)
    def test_incumbent_wire_rejects_duplicate_fields_invalid_numbers_and_unknown_shape(self):
        for index in (0,1):
            row=self.export['movements'][index];raw=row['payload'];purpose=row['purpose_id'];v=json.loads(raw)
            variants=[raw.replace('"amountMinor":'+str(v['amountMinor']), '"amountMinor":'+str(v['amountMinor'])+',"amountMinor":'+str(v['amountMinor']),1),
              raw.replace('"minor":'+str(v['allocations'][0]['minor']), '"minor":0,"minor":'+str(v['allocations'][0]['minor']),1),
              raw.replace('"amountMinor":'+str(v['amountMinor']),'"amountMinor":NaN',1),
              raw.replace('"amountMinor":'+str(v['amountMinor']),'"amountMinor":'+str(v['amountMinor'])+'.0',1),
              raw.replace('"amountMinor":'+str(v['amountMinor']),'"amountMinor":true',1),raw[:-1]+',"earned":true}']
            for wire in variants:
                with self.subTest(purpose=purpose,wire=wire[-180:]),self.assertRaises(jr.ReconciliationError):
                    rr.retained_valuation(wire,wire,jr.hash_text(wire),purpose)
    def test_strict_new_wire_still_rejects_unsorted_keys(self):
        row=self.export['movements'][-1];v=json.loads(row['payload']);v={'workId':v.pop('workId'),**v};wire=json.dumps(v,ensure_ascii=False,separators=(',',':'))
        self.assertNotEqual(wire,jr.canonical(v))
        with self.assertRaises(jr.ReconciliationError):rr.retained_valuation(wire,wire,jr.hash_text(wire),row['purpose_id'])
    def test_incumbent_rule_and_entitlement_substitution_rejected(self):
        for index in (0,1):
            row=self.export['movements'][index]
            for field in ('ruleId','entitlementId','policyId'):
                v=json.loads(row['payload'])
                if field=='entitlementId':v['allocations'][0][field]='0'*64
                else:v[field]='unrecognized'
                wire=json.dumps(v,separators=(',',':'))
                with self.assertRaises(jr.ReconciliationError):rr.retained_valuation(wire,wire,jr.hash_text(wire),row['purpose_id'])

if __name__=='__main__':unittest.main(verbosity=2)
