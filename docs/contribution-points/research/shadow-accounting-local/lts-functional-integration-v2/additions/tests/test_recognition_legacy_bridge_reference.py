"""Independent bridge audit tests, including actual durable scorer evidence."""
from copy import deepcopy
from pathlib import Path
import sys,unittest,tempfile
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts/recognition-expansion'))
import journal_reconcile as jr
import legacy_bridge as bridge
from test_recognition_overlap_reference import cli,descriptor_rows


def commands(label,amount=200,actor='github:101'):
    work='fixture:legacy-'+label; basis='fixture:old-basis'; prefix=work+'-'; policy=jr.digest(['old policy',label]);wd=jr.digest(['legacy exact proof',label]);shares={actor:amount}
    common={'work_id':work,'basis':basis}
    def c(kind,**extra):return {**common,'id':prefix+kind,'kind':kind,**extra}
    capture=c('capture',work_digest=wd,scope_digest=jr.digest(['legacy scope',label]),predecessor=None)
    decision=c('decision',authority_ref='fixture:decision-authority',reason='Preserved original shadow terms',policy_digest=policy,disposition='eligible',amount=amount,allocations=shares,capture_id=capture['id'],work_digest=wd,predecessor=None)
    decision_fields={'decision_id':decision['id'],'policy_digest':policy}
    clearance=c('clearance',**decision_fields,authority_ref='fixture:clearance-authority',cutoff_ref='fixture:old-cut',complete=True,overlap='clear',predecessor=None)
    auth=c('authorization',**decision_fields,authority_ref='fixture:execution-authority',execution_ref='fixture:old-execution',enabled=True,predecessor=None)
    permitted={**decision_fields,'clearance_id':clearance['id'],'authorization_id':auth['id'],'execution_ref':auth['execution_ref']}
    prepare=c('prepare',**permitted,amount=amount,allocations=shares)
    release=c('release',**permitted,pool_id=prepare['id'],predecessor=prepare['id'],authority_ref='fixture:release-authority',reason='Release protected original shadow entitlement')
    return [capture,decision,clearance,auth,prepare],release


def event(c,pos,status):
    return {k:c[k] for k in ('id','work_id','basis','kind')}|{'position':pos,'command':deepcopy(c),'acknowledgment':{'event_id':c['id'],'status':status,'mode':'shadow','earned':False}}


def simulated(label,*,amount=200,actor='github:101',position=1,released=False):
    cs,r=commands(label,amount,actor);p=cs[-1];es=[event(c,position+i,s) for i,(c,s) in enumerate(zip(cs,('captured','decision_recorded','clearance_recorded','authorization_recorded','prepared_shadow')))]
    if released:es.append(event(r,position+5,'released_shadow'))
    opening={'pool':{'work_id':p['work_id'],'basis':p['basis'],'id':p['id'],'original_amount':amount},'events':es,'entitlements':[{'work_id':p['work_id'],'basis':p['basis'],'beneficiary':actor,'original_amount':amount}]}
    source={'sourceKind':'legacy029','sourceId':p['id'],'sourceDigest':jr.digest(['simulated exact provider rows',opening])}
    mapping={'poolId':p['id'],'workId':'legacy:'+jr.digest(['canonical protected work',label]),'achievementDigest':jr.digest(['protected achievement',label]),'newUnits':[jr.digest(['protected unit',label])],'admissionOrdinal':10,'release':None if released else r}
    return opening,source,mapping


def outbox(rows):return [{k:e[k] for k in ('id','position','work_id','basis')} for row in rows for e in row['events'] if e['kind'] in ('prepare','hold','release','adjust')]

class LegacyReference(unittest.TestCase):
    def setUp(self):
        a=simulated('earned',amount=50,released=True);b=simulated('owed',position=10);self.snap=[a[0],b[0]];self.src=[a[1],b[1]];self.maps=[a[2],b[2]];self.plan=self.seal()
    def seal(self):return bridge.seal(self.snap,self.src,self.maps,20,jr.digest('independent synthetic transition approval'))
    def audit(self,rows=None,ob=None,unified=(),**kw):
        rows=self.snap if rows is None else rows;return bridge.audit(self.plan,rows,outbox(rows) if ob is None else ob,unified,**kw)
    def test_existing_earned_and_outstanding_distinguished(self):
        x=self.audit();self.assertEqual((x['releasedMinor'],x['outstandingMinor'],x['earned']),(50,200,False))
    def test_original_release_moves_same_allocation_once(self):
        rows=deepcopy(self.snap);rows[1]['events'].append(event(self.maps[1]['release'],99,'released_shadow'))
        x=self.audit(rows,projected={'github:101':250});self.assertEqual((x['releasedMinor'],x['outstandingMinor'],x['newReleases']),(250,0,1))
    def test_omitted_inventory_blocked(self):
        self.maps.pop();self.assertRaises(jr.ReconciliationError,self.seal)
    def test_altered_opening_amount_blocked(self):
        rows=deepcopy(self.snap);rows[1]['pool']['original_amount']+=1;self.assertRaises(jr.ReconciliationError,self.audit,rows)
    def test_prior_event_rewrite_blocked(self):
        rows=deepcopy(self.snap);rows[1]['events'][0]['command']['work_digest']='0'*64;self.assertRaises(jr.ReconciliationError,self.audit,rows)
    def test_unsealed_release_blocked(self):
        rows=deepcopy(self.snap);r=deepcopy(self.maps[1]['release']);r['policy_digest']='0'*64;rows[1]['events'].append(event(r,99,'released_shadow'));self.assertRaises(jr.ReconciliationError,self.audit,rows)
    def test_duplicate_release_blocked(self):
        rows=deepcopy(self.snap);rows[1]['events'] += [event(self.maps[1]['release'],99,'released_shadow'),event(self.maps[1]['release'],100,'released_shadow')];self.assertRaises(jr.ReconciliationError,self.audit,rows)
    def test_missing_outbox_detected(self):
        self.assertRaises(jr.ReconciliationError,self.audit,ob=outbox(self.snap)[:-1])
    def test_wrong_projected_totals_detected(self):
        with self.assertRaises(jr.ReconciliationError):self.audit(projected={'github:101':250})
    def test_unknown_legacy_obligation_stays_outstanding(self):
        self.maps[1]['release']=None;self.plan=self.seal();self.assertEqual(self.audit()['outstandingMinor'],200)
        rows=deepcopy(self.snap);rows[1]['events'].append(event(commands('owed')[1],99,'released_shadow'));self.assertRaises(jr.ReconciliationError,self.audit,rows)
    def test_overlap_between_old_pool_mappings_blocked(self):
        self.maps[1]['newUnits']=self.maps[0]['newUnits'];self.assertRaises(jr.ReconciliationError,self.seal)
    def test_post_cut_admission_cannot_claim_old_policy(self):
        self.maps[1]['admissionOrdinal']=20;self.assertRaises(jr.ReconciliationError,self.seal)
    def test_invalid_original_release_clearance(self):
        self.maps[1]['release']['clearance_id']='fixture:substitution';self.assertRaises(jr.ReconciliationError,self.seal)
    def test_cross_family_overlap_blocked(self):
        for f,value in [('workId',self.maps[1]['workId']),('effectDigest',self.maps[1]['achievementDigest']),('units',self.maps[1]['newUnits'])]:
            row={'workId':'e02:'+jr.digest('new work'),'effectDigest':jr.digest('new effect'),'units':[jr.digest('new unit')]};row[f]=value
            with self.subTest(field=f),self.assertRaises(jr.ReconciliationError):self.audit(unified=[row])
    def test_actual_durable_scoring_prior_prevents_same_achievement(self):
        with tempfile.TemporaryDirectory() as t:
            path=Path(t)/'prior.json';path.write_text('[]');original=cli('tests/fixtures/recognition-overlap-expansion.mjs','first',path,40);ds,_,_=descriptor_rows(original)
            self.maps[1].update(workId=ds[0]['workId'],achievementDigest=ds[0]['effectDigest'],newUnits=ds[0]['units']);self.plan=self.seal();prior,_=bridge.prior_coverage(self.plan);path.write_text(jr.canonical(prior))
            duplicate=cli('tests/fixtures/recognition-overlap-expansion.mjs','first',path,40);distinct=cli('tests/fixtures/recognition-overlap-expansion.mjs','second',path,45)
            self.assertEqual(len(jr.verify_bundle(duplicate)['entries']),0);self.assertEqual(len(jr.verify_bundle(distinct)['entries']),1)

if __name__=='__main__':unittest.main(verbosity=2)
