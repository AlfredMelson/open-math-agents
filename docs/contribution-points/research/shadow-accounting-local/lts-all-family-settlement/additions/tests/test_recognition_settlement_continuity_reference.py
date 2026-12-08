from copy import deepcopy
from pathlib import Path
import hashlib,json,sys,unittest
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'scripts/recognition-expansion'))
import settlement_continuity as sc

class SettlementReference(unittest.TestCase):
    def fixture(self):
        entries=[];expected={};reserved=[];auth=[];movements=[];ids=[]
        for i,(p,n) in enumerate([(p,300) for p in sc.FAMILIES]+[(sc.FAMILIES[-1],700)]):
            v={'workId':f'work-{i}','purposeId':p,'policyDigest':'policy','amountMinor':n,'allocations':[{'beneficiaryId':'alice','minor':n}]}
            raw=json.dumps(v,separators=(',',':'));d=hashlib.sha256(raw.encode()).hexdigest();ids.append(d)
            e={'valuationDigest':d,'workId':v['workId'],'purposeId':p,'policyDigest':'policy','accountingDigest':f'account-{i}'};entries.append(e);expected[d]={'payload':raw,'accountingDigest':e['accountingDigest']}
            reserved.append({'valuation_digest':d,'cut_digest':'parent','entry':e})
            auth.append({'valuation_digest':d,'cut_digest':'parent','authorization_id':f'auth-{i}'})
            movements.append({'valuation_digest':d,'purpose_id':p,'payload':raw,'authorization':{'id':f'auth-{i}'}})
        actual={'reserved_entries':reserved,'reserved_units':[{'cut_digest':'parent','unit_digest':f'unit-{i}','valuation_digest':d} for i,d in enumerate(ids)],'bound_authorizations':auth[:3],'movements':movements[:2]}
        replay={'earned':False,'movements':2,'reserved':5,'pending':3,'totalMinor':600,'balances':{'alice':600}}
        return entries,expected,actual,replay,set(ids[:2]),set(ids[:3])
    def test_exact_pending_census(self):
        r=sc.audit(*self.fixture());self.assertEqual((r['movements'],r['pending'],r['authorized'],r['totalMinor'],r['earned']),(2,3,3,600,False))
    def test_marginal_keeps_predecessor(self):
        e,x,*_=self.fixture();d=sc.choose_deferred(e,x);self.assertEqual(set(d),set(sc.FAMILIES));self.assertEqual(json.loads(x[d[sc.FAMILIES[-1]]]['payload'])['amountMinor'],700)
    def test_missing_family(self):
        e,x,*_=self.fixture();d=e.pop(0)['valuationDigest'];x.pop(d)
        with self.assertRaisesRegex(ValueError,'missing deferred family'):sc.choose_deferred(e,x)
    def test_changed_retained_bytes(self):
        f=self.fixture();next(iter(f[1].values()))['payload']+=' '
        with self.assertRaisesRegex(ValueError,'changed retained bytes'):sc.audit(*f)
    def test_duplicate_movement(self):
        f=self.fixture();f[2]['movements'].append(f[2]['movements'][0])
        with self.assertRaisesRegex(ValueError,'duplicate movement'):sc.audit(*f)
    def test_omitted_reservation(self):
        f=self.fixture();f[2]['reserved_entries'].pop()
        with self.assertRaisesRegex(ValueError,'census differs'):sc.audit(*f)
    def test_wrong_cut(self):
        f=self.fixture();f[2]['bound_authorizations'][0]['cut_digest']='successor'
        with self.assertRaisesRegex(ValueError,'cut substitution'):sc.audit(*f)
    def test_wrong_authorization(self):
        f=self.fixture();f[2]['movements'][0]['authorization']['id']='wrong'
        with self.assertRaisesRegex(ValueError,'authorization substituted'):sc.audit(*f)
    def test_wrong_projection(self):
        f=self.fixture();f[3]['balances']={'mallory':600}
        with self.assertRaisesRegex(ValueError,'independent journal replay differs'):sc.audit(*f)
    def test_prior_reservation_preserved(self):
        a=self.fixture()[2];b=deepcopy(a);b['reserved_entries'].append({'valuation_digest':'new','cut_digest':'successor','entry':{}});sc.preserved(a,b)
    def test_prior_unit_mutation(self):
        a=self.fixture()[2];b=deepcopy(a);b['reserved_units'][0]['unit_digest']='changed'
        with self.assertRaisesRegex(ValueError,'prior reserved_units changed'):sc.preserved(a,b)
    def test_prior_authorization_removed(self):
        a=self.fixture()[2];b=deepcopy(a);b['bound_authorizations'].pop()
        with self.assertRaisesRegex(ValueError,'prior bound_authorizations changed'):sc.preserved(a,b)

if __name__=='__main__':unittest.main(verbosity=2)
