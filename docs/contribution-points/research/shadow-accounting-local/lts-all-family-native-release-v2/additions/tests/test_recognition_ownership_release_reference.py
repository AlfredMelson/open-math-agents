"""Independent certificate replay tests, not SQL or browser qualification."""
from copy import deepcopy
from pathlib import Path
import sys,json,unittest
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts/recognition-expansion'))
import ownership_release_reconcile as rr

def fixture():
    p1,p2,scope=map(rr.sha,['p1','p2','scope']);moves=[];outbox=[];heads={};activity=[]
    rows=[('work-a','purpose-a',p1,300,['github:101']),('work-b','purpose-b',p2,50,['github:101']),('work-a','purpose-a',p1,300,['github:202','github:303'])]
    for i,(work,purpose,policy,total,actors) in enumerate(rows,1):
        previous=heads.get(work);pred=previous['digest'] if previous else None;q,r=divmod(total,len(actors));shares=[{'beneficiaryId':a,'entitlementId':rr.sha(a+work),'minor':q+(j<r)} for j,a in enumerate(actors)]
        v={'workId':work,'purposeId':purpose,'policyDigest':policy,'policyRevision':'fixture-v1','ruleId':'fixture-rule','evidenceDigest':rr.sha('evidence'+str(i)),'amountMinor':total,'band':'substantive' if total==300 else 'limited','allocations':shares}
        payload=json.dumps(v,separators=(',',':'));vd=rr.sha(payload);event=f'fixture:{i}';md=rr.sha(json.dumps(['automated-shadow-v1',event,vd,pred]));auth={'id':event,'valuation_digest':vd,'previous_movement_digest':pred,'expires_at':'2099-01-01T00:00:00+00:00','coverage':'complete','overlap':'clear','evidence_digest':rr.sha(event),'sequence':i}
        m={'sequence':i,'digest':md,'work_id':work,'purpose_id':purpose,'valuation_digest':vd,'payload':payload,'scorer_previous':pred,'previous_movement_digest':pred,'authorization_id':event,'authorization':auth};moves.append(m);heads[work]=m
        outbox.append({'movement_sequence':i,'movement_digest':md,'projected_at':'2026-12-07T10:01:00+00:00','recorded_at':'2026-12-07T10:00:00+00:00'})
    for seq,actor,delta in [(1,'github:101',300),(2,'github:101',50),(3,'github:101',-300),(3,'github:202',150),(3,'github:303',150)]:activity.append({'movement_sequence':seq,'beneficiary_id':actor,'delta_minor':delta})
    audited={'movements':moves,'outbox':outbox,'activity':activity,'totals':[{'beneficiary_id':a,'amount_minor':n} for a,n in [('github:101',50),('github:202',150),('github:303',150)]]}
    source=[{**{k:m[k] for k in ('sequence','work_id','purpose_id','valuation_digest','payload','scorer_previous','previous_movement_digest','authorization')},'movement_digest':m['digest'],'member_of_delta':True,'expiry_passed_at_recording':False} for m in moves]
    records=[]
    for work,m in heads.items():
        v=json.loads(m['payload']);records.append({'id':work,'earned':False,'valuation':{**{k:v[k] for k in ('amountMinor','band','ruleId','policyDigest','policyRevision','evidenceDigest')},'resultDigest':m['valuation_digest'],'allocations':[{'contributorId':a['beneficiaryId'],'amountMinor':a['minor']} for a in v['allocations']]}})
    plan={'records':records,'totalMinor':350,'policy':p1,'scope':scope}
    members=rr.line_digest(f"{m['sequence']}:{m['digest']}" for m in moves)
    cut={'generation':1,'epoch':3,'scope_digest':scope,'policy_digest':p1,'policy_set_digest':rr.policy_set_digest(p1,{p1,p2}),'base_generation':None,'base_revision':0,'through_revision':2,'new_count':3,'member_count':3,'delta_digest':members,'member_digest':members,'captured_at':'2026-12-07T10:02:00+00:00'}
    return cut,deepcopy(source),deepcopy(activity),audited,plan,3,2

class ReleaseReference(unittest.TestCase):
    def setUp(self):self.args=fixture()
    def verify(self):return rr.verify_cut(*self.args)
    def reject(self,fn,reason):
        fn(self.args)
        with self.assertRaisesRegex(ValueError,reason):self.verify()
    def test_exact_receipt(self):
        v=self.verify();self.assertEqual((v['movements'],v['totalMinor'],v['earned']),(3,350,False));self.assertEqual(v['balances'],{'github:101':50,'github:202':150,'github:303':150});self.assertEqual(v,self.verify())
    def test_missing_source(self):self.reject(lambda a:a[1].pop(),'source census')
    def test_reordered_source(self):self.reject(lambda a:a[1].reverse(),'source differs')
    def test_wrong_payload(self):self.reject(lambda a:a[1][0].update(payload='{}'),'source differs')
    def test_wrong_authorization(self):self.reject(lambda a:a[1][0]['authorization'].update(id='forged'),'source differs')
    def test_wrong_expiry(self):self.reject(lambda a:a[1][0].update(expiry_passed_at_recording=True),'source differs')
    def test_wrong_delta_membership(self):self.reject(lambda a:a[1][0].update(member_of_delta=False),'source differs')
    def test_wrong_policy_set(self):self.reject(lambda a:a[0].update(policy_set_digest='0'*64),'policy set')
    def test_wrong_scope(self):self.reject(lambda a:a[0].update(scope_digest='0'*64),'scope')
    def test_wrong_cut_member_digest(self):self.reject(lambda a:a[0].update(member_digest='0'*64),'membership')
    def test_wrong_cut_count(self):self.reject(lambda a:a[0].update(member_count=2),'membership')
    def test_wrong_through_revision(self):self.reject(lambda a:a[0].update(through_revision=1),'membership')
    def test_missing_activity(self):self.reject(lambda a:a[2].pop(),'publication activity')
    def test_extra_activity(self):self.reject(lambda a:a[2].append(deepcopy(a[2][0])),'publication activity')
    def test_changed_activity(self):self.reject(lambda a:a[2][0].update(delta_minor=301),'publication activity')
    def test_audited_activity_changed(self):self.reject(lambda a:a[3]['activity'][0].update(delta_minor=301),'audited activity')
    def test_audited_balance_changed(self):self.reject(lambda a:a[3]['totals'][0].update(amount_minor=51),'audited balances')
    def test_audited_outbox_pending(self):self.reject(lambda a:a[3]['outbox'][0].update(projected_at=None),'projected membership')
    def test_staged_current_head_changed(self):self.reject(lambda a:a[4]['records'][0]['valuation'].update(resultDigest='0'*64),'staged head')
    def test_staged_current_allocation_changed(self):self.reject(lambda a:a[4]['records'][0]['valuation']['allocations'][0].update(amountMinor=151),'staged head')
    def test_staged_earned_changed(self):self.reject(lambda a:a[4]['records'][0].update(earned=True),'staged head')
    def test_staged_total_changed(self):self.reject(lambda a:a[4].update(totalMinor=351),'census or total')

if __name__=='__main__':unittest.main(verbosity=2)
