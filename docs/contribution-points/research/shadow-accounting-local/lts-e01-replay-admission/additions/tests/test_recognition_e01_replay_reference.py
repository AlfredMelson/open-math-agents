"""Independent exact-scope replay tests. No SQL or real award claims."""
from copy import deepcopy
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import json,shutil,subprocess,sys,tempfile,unittest
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts/recognition-expansion'))
import journal_reconcile as jr
import e01_replay_admission as replay
from unified_reconcile import curve


def bundle_fixture(lengths=(800,900,800,600),**options):
    if not options:
        args=[shutil.which('node'),str(ROOT/'tests/fixtures/recognition-marginal-journal-fixture.mjs'),json.dumps(lengths)]
    else:
        args=[shutil.which('node'),'--input-type=module','-e',f"import {{marginalFixture}} from './tests/fixtures/recognition-marginal-journal-fixture.mjs';const r=marginalFixture({json.dumps(lengths)},{json.dumps(options)}).result;if(r.status!=='prepared-marginal-shadow-cut')throw Error(JSON.stringify(r));console.log(JSON.stringify(r));"]
    return json.loads(subprocess.run(args,cwd=ROOT,check=True,capture_output=True,text=True,timeout=60).stdout)


def snapshot_fixture(bundle,corrected=True):
    doc=jr.exact_json(bundle['wire']);records=[];balances=defaultdict(int)
    def record(v,vd,effect,source,target,correct):
        def view(value,d):return {**{k:value[k] for k in ('amountMinor','band','policyRevision','policyDigest','evidenceDigest','ruleId')},'resultDigest':d,'allocations':[{k:s[k] for k in ('beneficiaryId','minor')} for s in value['allocations']]}
        md=jr.digest(['movement',vd]);prior=view(v,vd);history=[{'movementDigest':md,'previousMovementDigest':None,'revisionDigest':None,'valuation':prior}];current=prior
        if correct:
            new={**v,'allocations':replay.shares(v['workId'],v['amountMinor'],['github:303','github:404']),'evidenceDigest':jr.digest(['ownership correction',vd])};nd=jr.digest(new);current=view(new,nd)
            history.append({'movementDigest':jr.digest(['movement',nd]),'previousMovementDigest':md,'revisionDigest':jr.digest(['revision',nd]),'valuation':current})
        for s in current['allocations']:balances[s['beneficiaryId']]+=s['minor']
        return {'workId':v['workId'],'purposeId':v['purposeId'],'targetId':target,'sourceCutDigest':jr.digest('original cut'),'effectDigest':effect,'sourceDigest':source,'capturedAt':'2026-01-01T00:00:00Z','status':'corrected' if correct else 'recognized','current':current,'history':history,'earned':False}
    for r in doc['rows']:
        if r['valuation']:
            records.append(record(r['valuation'],r['valuationDigest'],r['effectDigest'],r['sourceDigest'],doc['frontier']['body']['targetId'],corrected and not records))
    other={'workId':'expanded:'+jr.digest('unrelated work'),'purposeId':'expanded-recognition-shadow','amountMinor':1234,'band':'fixture','policyRevision':'fixture','policyDigest':jr.digest('other policy'),'evidenceDigest':jr.digest('other source'),'ruleId':'fixture','allocations':[{'beneficiaryId':'github:101','minor':1234}]}
    records.append(record(other,jr.digest(other),jr.digest('other effect'),other['evidenceDigest'],'unrelated-target',False));records.sort(key=lambda r:r['workId'])
    return {'schema':'lts.recognition.ownership-read-rehearsal.v1','activeCut':jr.digest('active cut'),'journalDigest':jr.digest('opening checkpoint'),'records':records,'balances':dict(balances),'totalMinor':sum(balances.values()),'earned':False,'publicationAuthorized':False}


def signed_request(bundle,snapshot,excluded,node=None):
    doc=jr.exact_json(bundle['wire']);issuers=sorted({x['issuer'] for x in [doc['policy'],doc['frontier']]+[r[k] for r in doc['rows'] for k in ('measurement','ownership')]})
    request={'head':replay.head_body(bundle,snapshot),'invalidations':[replay.invalidation(bundle,e,jr.digest(['synthetic invalidity witness',e])) for e in sorted(excluded)],'originalIssuers':issuers}
    with tempfile.TemporaryDirectory() as d:
        p=Path(d)/'e01-review.json';p.write_text(jr.canonical(request))
        receipts=json.loads(subprocess.run([str(node or shutil.which('node')),str(ROOT/'tests/fixtures/recognition-e01-replay-review.mjs'),str(p)],cwd=ROOT,check=True,capture_output=True,text=True,timeout=90).stdout)
    return replay.packet(bundle,snapshot,receipts['custody'],receipts['review'])

class ReplayReference(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bundle=bundle_fixture();cls.snapshot=snapshot_fixture(cls.bundle);cls.rows=jr.exact_json(cls.bundle['wire'])['rows'];cls.effects=[r['effectDigest'] for r in cls.rows];cls.valid=signed_request(cls.bundle,cls.snapshot,cls.effects[:1]);cls.plan=cls.valid['plan']
    def prepare(self,excluded):return signed_request(self.bundle,self.snapshot,excluded)['plan']
    def test_exact_cascade(self):
        p=self.plan;self.assertEqual([r['beforeMinor'] for r in p['rows']],[300,0,0,700]);self.assertEqual([r['afterMinor'] for r in p['rows']],[0,50,250,700]);self.assertEqual([r['action'] for r in p['rows']],['reverse','open','open','retain']);self.assertEqual((p['newlyPositive'],p['reversed'],p['revised']),(2,1,0));self.assertEqual(p['globalAfterMinor'],2234);self.assertFalse(p['earned']);self.assertFalse(p['postingAuthorized'])
    def test_debit_current_not_original_owners(self):
        first=self.plan['rows'][0];self.assertEqual(first['owners'],['github:303','github:404']);self.assertEqual([(d['beneficiaryId'],d['minorDelta']) for d in first['deltas']],[('github:303',-150),('github:404',-150)]);self.assertNotEqual(first['headMovement'],first['originalMovement']);self.assertEqual(self.plan['proposedBalances'],{'github:101':1734,'github:202':500})
    def test_zero_candidate_opens_exact_scope_id(self):
        for r in self.plan['rows'][1:3]:
            self.assertIsNone(r['originalMovement']);self.assertIsNone(r['headMovement']);self.assertIsNone(r['headValuation']);self.assertIsNone(r['beforeUnit']);self.assertTrue(r['afterUnit']);self.assertEqual(sum(a['minor'] for a in r['afterAllocations']),r['afterMinor'])
    def test_split_reservation_not_duplicate_new_effect(self):
        first,second,third,last=self.plan['rows'];self.assertEqual(second['overlappingOriginalReservations'],[{'effectDigest':first['effectDigest'],'unitDigest':first['beforeUnit'],'overlap':[1000,900]}]);self.assertEqual(third['overlappingOriginalReservations'],[{'effectDigest':first['effectDigest'],'unitDigest':first['beforeUnit'],'overlap':[900,800]}]);self.assertEqual(last['afterUnit'],last['beforeUnit'])
    def test_exact_digest_transfer_to_different_effect(self):
        first,second,third,last=self.prepare(self.effects[:2])['rows'];self.assertEqual(third['afterMinor'],300);self.assertEqual(first['beforeUnit'],third['afterUnit']);self.assertNotEqual(first['effectDigest'],third['effectDigest']);self.assertEqual(third['overlappingOriginalReservations'],[{'effectDigest':first['effectDigest'],'unitDigest':first['beforeUnit'],'overlap':[1000,800]}])
    def test_terminal_reversal_reduces_global_total(self):
        p=self.prepare(self.effects[-1:]);self.assertEqual([r['afterMinor'] for r in p['rows']],[300,0,0,0]);self.assertEqual(p['globalAfterMinor'],1534);self.assertEqual(p['proposedBestChars'],800)
    def test_full_scope_reversal_preserves_unrelated(self):
        p=self.prepare(self.effects);self.assertEqual(p['proposedMinor'],0);self.assertEqual(p['proposedBalances'],{'github:101':1234});self.assertEqual(p['proposedBestChars'],1000)
    def test_zero_only_invalidation_is_audited(self):
        p=self.prepare(self.effects[1:2]);self.assertEqual([r['afterMinor'] for r in p['rows']],[300,0,0,700]);self.assertEqual(p['rows'][1]['excluded'],True);self.assertEqual(p['newlyPositive']+p['reversed']+p['revised'],0)
    def test_opening_frontier_is_not_repaid(self):
        b=bundle_fixture((800,600),prior=850);s=snapshot_fixture(b,False);d=jr.exact_json(b['wire']);p=signed_request(b,s,[d['rows'][-1]['effectDigest']])['plan'];self.assertEqual(p['openingBestChars'],850);self.assertEqual(p['proposedMinor'],curve(d['policy']['body'],1000,800)-curve(d['policy']['body'],1000,850));self.assertEqual(p['globalAfterMinor'],1234+p['proposedMinor'])
    def test_all_nonempty_subsets_conserve(self):
        d=jr.exact_json(self.bundle['wire']);p=d['policy']['body'];f=d['frontier']['body']
        for n in range(1,len(self.effects)+1):
            for subset in combinations(self.effects,n):
                plan=self.prepare(subset);best=min([f['bestPriorChars']]+[r['measurement']['body']['normalizedChars'] for r in self.rows if r['effectDigest'] not in subset]);self.assertEqual(plan['proposedMinor'],curve(p,f['anchorChars'],best)-curve(p,f['anchorChars'],f['bestPriorChars']));self.assertEqual(plan['globalAfterMinor'],1234+plan['proposedMinor'])
    def test_no_mutation_and_deterministic(self):
        b,s,p=deepcopy(self.bundle),deepcopy(self.snapshot),deepcopy(self.valid);self.assertEqual(replay.verify_packet(b,s,p),self.valid);self.assertEqual((b,s,p),(self.bundle,self.snapshot,self.valid))
    def reject_plan(self,mutator):
        x=deepcopy(self.valid);mutator(x['plan']);x['planDigest']=jr.digest(x['plan'])
        with self.assertRaisesRegex(ValueError,'exact replay plan differs'):replay.verify_packet(self.bundle,self.snapshot,x)
    def test_removed_zero_row(self):self.reject_plan(lambda p:p['rows'].pop(1))
    def test_forged_interval(self):self.reject_plan(lambda p:p['rows'][1].update(afterInterval=[1000,800]))
    def test_removed_original_overlap(self):self.reject_plan(lambda p:p['rows'][2].update(overlappingOriginalReservations=[]))
    def test_wrong_recipient(self):self.reject_plan(lambda p:p['rows'][1]['afterAllocations'][0].update(beneficiaryId='github:999'))
    def test_wrong_head(self):self.reject_plan(lambda p:p['rows'][0].update(headMovement=jr.digest('forged')))
    def test_wrong_delta(self):self.reject_plan(lambda p:p['rows'][0]['deltas'][0].update(minorDelta=-149))
    def test_wrong_global_balance(self):self.reject_plan(lambda p:p['proposedBalances'].update({'github:101':1}))
    def test_posting_flag_not_accepted(self):self.reject_plan(lambda p:p.update(postingAuthorized=True))
    def test_stale_snapshot(self):
        x=deepcopy(self.snapshot);x['journalDigest']=jr.digest('new journal')
        with self.assertRaisesRegex(ValueError,'scope custody differs'):replay.verify_packet(self.bundle,x,self.valid)
    def test_missing_current_record_even_adjusted_balance(self):
        x=deepcopy(self.snapshot);i=next(i for i,r in enumerate(x['records']) if r['purposeId']==replay.PURPOSE);old=x['records'].pop(i)
        for s in old['current']['allocations']:
            x['balances'][s['beneficiaryId']]-=s['minor'];x['totalMinor']-=s['minor']
        x['balances']={a:v for a,v in x['balances'].items() if v}
        with self.assertRaisesRegex(ValueError,'incomplete live marginal census'):replay.context(self.bundle,x)
    def test_duplicate_invalidations(self):
        x=self.valid['review']['body']['invalidations']
        with self.assertRaisesRegex(ValueError,'duplicate or unordered'):replay.review_body(self.valid['custody'],self.bundle,x+x)
    def test_forged_measurement_binding(self):
        x=deepcopy(self.valid['review']['body']['invalidations']);x[0]['measurementDigest']=jr.digest('wrong measurement')
        with self.assertRaisesRegex(ValueError,'exact retained comparison'):replay.review_body(self.valid['custody'],self.bundle,x)
    def test_unknown_effect(self):
        with self.assertRaisesRegex(ValueError,'unknown invalidation'):replay.invalidation(self.bundle,jr.digest('unseen effect'),jr.digest('witness'))
    def test_incomplete_review(self):
        x=deepcopy(self.valid);x['review']['body']['retainedMeasurementsValid']=False
        with self.assertRaisesRegex(ValueError,'review does not bind'):replay.verify_packet(self.bundle,self.snapshot,x)
    def test_invalid_opening_granularity(self):
        with self.assertRaisesRegex(ValueError,'granularity'):replay.shares('e01m:'+jr.digest('work'),1,['github:101','github:202'])
    def reservation_fixture(self, plan):
        ex={'units':[],'reserved_entries':[],'reserved_units':[]}
        cut=jr.digest('reserved cut')
        for r in plan['rows']:
            if r['beforeUnit']:
                vd=jr.digest(['reserved',r['workId']]);e=r['effectDigest'];u=r['beforeUnit']
                ex['units'].append({'unit_digest':u,'achievement_digest':e});ex['reserved_entries'].append({'cut_digest':cut,'valuation_digest':vd,'entry':{'effectDigest':e}});ex['reserved_units'].append({'cut_digest':cut,'valuation_digest':vd,'unit_digest':u})
        return ex
    def test_exact_unit_transfer_passes_global_reservation_check(self):
        plan=self.prepare(self.effects[:2]);self.assertTrue(replay.check_global_units(plan,self.reservation_fixture(plan)))
    def test_cross_family_origin_conflict(self):
        ex=self.reservation_fixture(self.plan);ex['units'].append({'unit_digest':self.plan['rows'][1]['afterUnit'],'achievement_digest':jr.digest('other family')})
        with self.assertRaisesRegex(ValueError,'different reserved effect'):replay.check_global_units(self.plan,ex)
    def test_cross_family_pending_reservation_conflict(self):
        ex=self.reservation_fixture(self.plan);c=jr.digest('other cut');v=jr.digest('other valuation');e=jr.digest('other family');u=self.plan['rows'][1]['afterUnit'];ex['reserved_entries'].append({'cut_digest':c,'valuation_digest':v,'entry':{'effectDigest':e}});ex['reserved_units'].append({'cut_digest':c,'valuation_digest':v,'unit_digest':u})
        with self.assertRaisesRegex(ValueError,'different reserved effect'):replay.check_global_units(self.plan,ex)
    def test_missing_original_reservation(self):
        ex=self.reservation_fixture(self.plan);ex['units'].pop(0)
        with self.assertRaisesRegex(ValueError,'missing or changed original'):replay.check_global_units(self.plan,ex)
    def test_preserve_earlier_owners_when_no_economic_change(self):
        p=self.prepare(self.effects[1:2]);self.assertEqual(p['rows'][0]['beforeAllocations'],p['rows'][0]['afterAllocations']);self.assertEqual(p['proposedBalances'],self.snapshot['balances'])

if __name__=='__main__':unittest.main(verbosity=2)
