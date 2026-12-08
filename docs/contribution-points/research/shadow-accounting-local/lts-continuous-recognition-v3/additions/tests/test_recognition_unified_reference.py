"""Independent reference tests for the unified qualification candidate."""
from copy import deepcopy
import json,os,shutil,subprocess,sys,unittest
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'scripts/recognition-expansion'))
import journal_reconcile as jr
import unified_reconcile as ur

def fixture(lengths):
    p=subprocess.run([shutil.which('node'),str(ROOT/'tests/fixtures/recognition-marginal-journal-fixture.mjs'),json.dumps(lengths),'a'*64],capture_output=True,check=True,text=True,cwd=ROOT,env={'PATH':os.defpath});return json.loads(p.stdout)
def repack(doc):
    wire=jr.canonical(doc);return {'wire':wire,'digest':jr.hash_text(wire)}
def reference_export(bundle,positive):
    cut=jr.exact_json(bundle['wire']);e={r['valuationDigest']:r for r in cut['entries']};expected={};x={k:[] for k in ('movements','outbox','origins','units','activity','totals')};balances={}
    for i,(k,r) in enumerate(positive.items(),1):
        v=r['valuation'];raw=jr.canonical(v);ad=r['accountingDigest'];event='fixture:'+str(i);md=jr.hash_text(json.dumps(['automated-shadow-v1',event,k,None]));expected[k]={'payload':raw,'accountingDigest':ad}
        x['movements'].append({'sequence':i,'digest':md,'valuation_digest':k,'payload':raw,'previous_movement_digest':None,'scorer_previous':None,'work_id':v['workId'],'purpose_id':v['purposeId'],
            'authorization':{'id':event,'valuation_digest':k,'evidence_digest':ad,'coverage':'complete','overlap':'clear','previous_movement_digest':None,'expires_at':'2099-01-01T00:00:00Z'}})
        x['outbox'].append({'movement_sequence':i,'movement_digest':md,'recorded_at':'2026-01-01T00:00:00Z','projected_at':'2026-01-01T00:00:01Z'});x['origins'].append({'achievement_digest':e[k]['effectDigest'],'work_id':v['workId'],'valuation_digest':k,'movement_digest':md})
        x['units'].extend({'unit_digest':u,'achievement_digest':e[k]['effectDigest']} for u in e[k]['units'])
        for a in v['allocations']:
            actor=a['beneficiaryId'];balances[actor]=balances.get(actor,0)+a['minor'];x['activity'].append({'movement_sequence':i,'beneficiary_id':actor,'delta_minor':a['minor']})
    x['totals']=[{'beneficiary_id':a,'amount_minor':n} for a,n in balances.items()];return expected,x
class UnifiedReference(unittest.TestCase):
    @classmethod
    def setUpClass(cls):cls.raw=fixture([800,900,800,600]);cls.m=cls.raw['marginal'];cls.u=cls.raw['unified'];cls.positive=ur.marginal(cls.m)
    def test_exact_marginal_and_zero(self):
        self.assertEqual([r['marginalMinor'] for r in jr.exact_json(self.m['wire'])['rows']],[300,0,0,700]);self.assertEqual(sum(r['valuation']['amountMinor'] for r in self.positive.values()),1000)
    def test_split_invariance(self):self.assertEqual(sum(r['valuation']['amountMinor'] for r in ur.marginal(fixture([600])['marginal']).values()),1000)
    def test_replay_reference(self):
        expected,x=reference_export(self.u,self.positive);self.assertEqual(ur.verify_mixed(self.u,expected,x),{'movements':2,'units':2,'balances':{'github:101':500,'github:202':500},'totalMinor':1000,'earned':False})
    def test_tampered_amount(self):
        for field in ('marginalMinor','cumulativeMinor','bestChars','previousBestChars'):
            doc=jr.exact_json(self.m['wire']);doc['rows'][0][field]+=1
            with self.assertRaises(jr.ReconciliationError):ur.marginal(repack(doc))
    def test_tampered_owner_or_allocation(self):
        doc=jr.exact_json(self.m['wire']);doc['rows'][0]['valuation']['allocations'][0]['minor']+=1
        with self.assertRaises(jr.ReconciliationError):ur.marginal(repack(doc))
    def test_invalid_zero_award(self):
        doc=jr.exact_json(self.m['wire']);doc['rows'][1]['valuation']=doc['rows'][0]['valuation']
        with self.assertRaises(jr.ReconciliationError):ur.marginal(repack(doc))
    def test_reversed_chronology(self):
        doc=jr.exact_json(self.m['wire']);doc['rows'].reverse()
        with self.assertRaises(jr.ReconciliationError):ur.marginal(repack(doc))
    def test_changed_source(self):
        doc=jr.exact_json(self.m['wire']);doc['rows'][0]['sourceDigest']='0'*64
        with self.assertRaises(jr.ReconciliationError):ur.marginal(repack(doc))
    def test_projection_or_origin_omissions(self):
        expected,x=reference_export(self.u,self.positive)
        for field in ('movements','outbox','origins','units','activity','totals'):
            y=deepcopy(x);y[field].pop()
            with self.assertRaises(jr.ReconciliationError):ur.verify_mixed(self.u,expected,y)
    def test_duplicate_or_changed_effect(self):
        expected,x=reference_export(self.u,self.positive);doc=jr.exact_json(self.u['wire']);doc['entries'][1]['effectDigest']=doc['entries'][0]['effectDigest']
        with self.assertRaises(jr.ReconciliationError):ur.verify_mixed(repack(doc),expected,x)
    def test_overlapping_unit(self):
        expected,x=reference_export(self.u,self.positive);doc=jr.exact_json(self.u['wire']);doc['entries'][1]['units']=doc['entries'][0]['units']
        with self.assertRaises(jr.ReconciliationError):ur.verify_mixed(repack(doc),expected,x)
    def test_expired_authorization(self):
        expected,x=reference_export(self.u,self.positive);x['movements'][0]['authorization']['expires_at']='2025-01-01T00:00:00Z'
        with self.assertRaises(jr.ReconciliationError):ur.verify_mixed(self.u,expected,x)
    def test_changed_payload(self):
        expected,x=reference_export(self.u,self.positive);x['movements'][0]['payload']='{}'
        with self.assertRaises(jr.ReconciliationError):ur.verify_mixed(self.u,expected,x)
    def test_exceptional_exact_range(self):
        p=jr.exact_json(self.m['wire'])['policy']['body'];p['exceptionalRateMinorPerChar']=10;self.assertEqual(ur.curve(p,1000,100),3010)
        p['exceptionalRateMinorPerChar']=9007199254740991
        with self.assertRaises(jr.ReconciliationError):ur.curve(p,1000,100)
if __name__=='__main__':unittest.main(verbosity=2)
