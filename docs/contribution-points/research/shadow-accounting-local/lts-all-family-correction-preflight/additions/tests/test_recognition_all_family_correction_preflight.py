"""Independent exact arithmetic and binding tests; no database or issuance."""
from copy import deepcopy
from pathlib import Path
import json,shutil,subprocess,sys,tempfile,unittest
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts/recognition-expansion'))
import all_family_correction_preflight as af
import journal_reconcile as jr
from rotating_reconcile import INCUMBENT_RULES


def fixture():
    ex={k:[] for k in ('movements','reserved_entries','origins','units','bound_authorizations','reserved_units','activity','totals')};ex['active_cut']=jr.digest('current cut');entries=[];expected={}
    for i,p in enumerate(af.FAMILIES,1):
        if p in INCUMBENT_RULES:policy,rule,prefix=INCUMBENT_RULES[p]
        else:policy,rule,prefix='fixture','fixture-v1','expanded:' if p==af.FAMILIES[0] else 'e01m:'
        w=prefix+jr.digest(['work',p]);effect=jr.digest(['effect',p]);units=[jr.digest(['unit',p])];pd=jr.digest(['policy',p]);cut=jr.digest(['cut',p]);account=jr.digest(['account',p]);source=jr.digest(['source',p]);auth=f'fixture:auth-{i}'
        v={'policyId':policy,'policyRevision':'fixture-v1','policyDigest':pd,'ruleId':rule,'workId':w,'purposeId':p,'band':'marginal' if p==af.MARGINAL else 'substantive','amountMinor':300,'evidenceDigest':jr.digest(['original',p])}
        if p in af.MODERN:v.update(achievementDigest=effect,newUnits=units)
        v['allocations']=af.allocations(v,['github:101']);raw=af.compact(v,p);vd=jr.hash_text(raw);md=jr.hash_text(json.dumps(['automated-shadow-v1',auth,vd,None]))
        e={'workId':w,'purposeId':p,'valuationDigest':vd,'accountingDigest':account,'policyDigest':pd,'effectDigest':effect,'units':units,'sourceDigest':source};entries.append(e);expected[vd]={'payload':raw,'accountingDigest':account}
        ex['movements'].append({'sequence':i,'digest':md,'valuation_digest':vd,'work_id':w,'purpose_id':p,'payload':raw,'previous_movement_digest':None,'scorer_previous':None,'authorization':{'id':auth,'valuation_digest':vd,'evidence_digest':account,'coverage':'complete','overlap':'clear','previous_movement_digest':None}})
        ex['reserved_entries'].append({'cut_digest':cut,'valuation_digest':vd,'entry':e});ex['origins'].append({'achievement_digest':effect,'work_id':w,'valuation_digest':vd,'movement_digest':md});ex['units'].append({'unit_digest':units[0],'achievement_digest':effect});ex['reserved_units'].append({'cut_digest':cut,'valuation_digest':vd,'unit_digest':units[0]});ex['bound_authorizations'].append({'cut_digest':cut,'valuation_digest':vd,'authorization_id':auth});ex['activity'].append({'movement_sequence':i,'beneficiary_id':'github:101','delta_minor':300})
    ex['totals']=[{'beneficiary_id':'github:101','amount_minor':1200}];return entries,expected,ex


def signed_plans(requests):
    with tempfile.TemporaryDirectory() as d:
        f=Path(d)/'requests.json';f.write_text(jr.canonical(requests));return json.loads(subprocess.run([shutil.which('node'),str(ROOT/'tests/fixtures/recognition-ownership-correction-preflight.mjs'),str(f)],check=True,capture_output=True,text=True,cwd=ROOT,timeout=60).stdout)


class CorrectionReference(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.opening=af.opening_items(*fixture());cls.requests=[{**x,'beneficiaries':['github:303','github:404']} for x in cls.opening['items'].values()];cls.plans=signed_plans(cls.requests)
        cls.marginal=json.loads(subprocess.run([shutil.which('node'),str(ROOT/'tests/fixtures/recognition-marginal-journal-fixture.mjs'),'[800,900,800,600]'],check=True,capture_output=True,text=True,cwd=ROOT,timeout=60).stdout)
        cls.effects=[r['effectDigest'] for r in jr.exact_json(cls.marginal['wire'])['rows']]
    def test_exact_four_families(self):
        out=af.simulate(self.opening,self.requests,self.plans);self.assertEqual(out['correctedWorks'],4);self.assertEqual(out['families'],sorted(af.FAMILIES));self.assertEqual(out['balances'],{'github:303':600,'github:404':600});self.assertEqual(out['totalMinor'],1200);self.assertEqual(out['reservationDigest'],self.opening['reservationDigest']);self.assertFalse(out['postingAuthorized'])
    def test_unrelated_originals_preserved(self):
        out=af.simulate(self.opening,self.requests[:1],self.plans[:1]);self.assertEqual(out['balances'],{'github:101':900,'github:303':150,'github:404':150});self.assertEqual(out['unchangedWorks'],3)
    def test_repeat_is_nonposting_deterministic(self):
        before=deepcopy(self.opening);self.assertEqual(af.simulate(self.opening,self.requests,self.plans),af.simulate(self.opening,self.requests,self.plans));self.assertEqual(self.opening,before)
    def test_duplicate_predecessor(self):
        with self.assertRaisesRegex(ValueError,'competing'):af.simulate(self.opening,self.requests[:1]*2,self.plans[:1]*2)
    def test_altered_opening_reservation(self):
        x=fixture();x[2]['reserved_units'][0]['valuation_digest']=x[2]['reserved_units'][1]['valuation_digest'];
        with self.assertRaisesRegex(ValueError,'unit ownership'):af.opening_items(*x)
    def test_missing_original(self):
        x=fixture();x[2]['movements'].pop();
        with self.assertRaisesRegex(ValueError,'incomplete'):af.opening_items(*x)
    def test_stale_movement(self):
        x=fixture();x[2]['movements'][0]['previous_movement_digest']=jr.digest('old');
        with self.assertRaisesRegex(ValueError,'original head'):af.opening_items(*x)
    def test_incomplete_projection(self):
        x=fixture();x[2]['activity'].pop();
        with self.assertRaisesRegex(ValueError,'activity differs'):af.opening_items(*x)
    def test_forged_delta_even_when_rehashed(self):
        plans=deepcopy(self.plans);r=plans[0]['result'];r['plan']['deltas'][0]['minorDelta']+=1;r['planDigest']=jr.digest(r['plan']);
        with self.assertRaisesRegex(ValueError,'recomputed correction differs'):af.simulate(self.opening,self.requests,plans)
    def test_wrong_ownership_review(self):
        plans=deepcopy(self.plans);plans[0]['review']['body']['beneficiaries']=['github:999'];
        with self.assertRaisesRegex(ValueError,'ownership decision'):af.simulate(self.opening,self.requests,plans)
    def test_wrong_wire_order(self):
        plans=deepcopy(self.plans);p=plans[1]['result']['plan'];p['candidateWire']=jr.canonical(json.loads(p['candidateWire']));p['candidateDigest']=jr.hash_text(p['candidateWire']);plans[1]['result']['planDigest']=jr.digest(p)
        with self.assertRaisesRegex(ValueError,'recomputed correction differs'):af.simulate(self.opening,self.requests,plans)
    def test_head_substitution(self):
        req=deepcopy(self.requests);req[0]['head']['sourceCutDigest']=jr.digest('wrong cut');
        with self.assertRaisesRegex(ValueError,'stale'):af.simulate(self.opening,req,self.plans)
    def test_cumulative_positive_overflow(self):
        x=deepcopy(self.opening);x['positiveHistory']['github:303']=af.MAX64-10;
        with self.assertRaisesRegex(ValueError,'overflow'):af.simulate(x,self.requests,self.plans)
    def test_negative_balance(self):
        x=deepcopy(self.opening);x['balances']['github:101']=100;
        with self.assertRaisesRegex(ValueError,'underflow'):af.simulate(x,self.requests,self.plans)
    def test_marginal_first_effect_invalidation(self):
        r=af.marginal_invalidation_sensitivity(self.marginal,{self.effects[0]});self.assertEqual([x['beforeMinor'] for x in r['rows']],[300,0,0,700]);self.assertEqual([x['afterMinor'] for x in r['rows']],[0,50,250,700]);self.assertEqual((r['beforeMinor'],r['afterMinor'],r['newlyPositive']),(1000,1000,2));self.assertEqual(r['status'],'HELD_REQUIRES_ATOMIC_E01_SCOPE_REPLAY');self.assertFalse(r['postingAuthorized'])
    def test_marginal_last_effect_invalidation(self):
        r=af.marginal_invalidation_sensitivity(self.marginal,{self.effects[-1]});self.assertEqual([x['afterMinor'] for x in r['rows']],[300,0,0,0]);self.assertEqual(r['afterMinor'],300)
    def test_marginal_all_excluded(self):
        r=af.marginal_invalidation_sensitivity(self.marginal,set(self.effects));self.assertEqual(r['afterMinor'],0)
    def test_marginal_unknown_exclusion(self):
        with self.assertRaisesRegex(ValueError,'invalidity scope'):af.marginal_invalidation_sensitivity(self.marginal,{jr.digest('absent')})
    def test_marginal_changed_wire(self):
        bad=deepcopy(self.marginal);bad['wire']+=' ';
        with self.assertRaises(ValueError):af.marginal_invalidation_sensitivity(bad,{self.effects[0]})

if __name__=='__main__':unittest.main(verbosity=2)
