"""Independent posting census and corruption tests using the inherited signed fixtures."""
from copy import deepcopy
from collections import defaultdict
from itertools import combinations
import json,unittest
from test_recognition_e01_replay_reference import bundle_fixture,snapshot_fixture,signed_request,jr
import e01_atomic_reconcile as atomic


def fixture_exports(packet,snapshot):
    p=packet['plan'];permit='fixture:atomic-current';items=atomic.expected_items(packet,permit)
    before={k:[] for k in ('movements','outbox','origins','units','activity','totals','overlap_links','priority_pins','reserved_entries','reserved_units','bound_authorizations')};before['active_cut']=p['activeCut'];balances=defaultdict(int);heads={};seq=0
    rows={r['workId']:r for r in p['rows']}
    for r in snapshot['records']:
        previous={}
        for h in r['history']:
            seq+=1;v=h['valuation'];md=h['movementDigest'];actors={s['beneficiaryId']:s['minor'] for s in v['allocations']};payload={**v,'allocations':[{'beneficiaryId':a,'entitlementId':jr.digest(['lts.expansion.entitlement.v1',r['workId'],a]),'minor':n} for a,n in sorted(actors.items())],'newUnits':[rows[r['workId']]['beforeUnit']] if r['workId'] in rows else []}
            before['movements'].append({'sequence':seq,'digest':md,'work_id':r['workId'],'purpose_id':r['purposeId'],'payload':jr.canonical(payload),'previous_movement_digest':h['previousMovementDigest']})
            before['outbox'].append({'movement_sequence':seq,'movement_digest':md,'projected_at':'opening'})
            for actor in sorted(set(previous)|set(actors)):
                delta=actors.get(actor,0)-previous.get(actor,0)
                if delta:before['activity'].append({'movement_sequence':seq,'beneficiary_id':actor,'delta_minor':delta});balances[actor]+=delta
            previous=actors
    before['totals']=[{'beneficiary_id':a,'amount_minor':n} for a,n in balances.items()];before['units']=[{'unit_digest':r['beforeUnit'],'achievement_digest':r['effectDigest']} for r in p['rows'] if r['beforeUnit']]
    after=deepcopy(before)
    for i in items:
        if i['valuation_digest'] is None:continue
        seq+=1;r=i['row_doc'];md=i['movement_digest'];parent=r['headMovement'];a={'id':i['authorization_id'],'valuation_digest':i['valuation_digest'],'evidence_digest':i['accounting_digest'],'coverage':'complete','overlap':'clear','previous_movement_digest':parent}
        after['movements'].append({'sequence':seq,'digest':md,'work_id':i['work_id'],'purpose_id':atomic.PURPOSE,'payload':i['payload'],'valuation_digest':i['valuation_digest'],'previous_movement_digest':parent,'scorer_previous':parent,'authorization_id':a['id'],'authorization':a})
        after['outbox'].append({'movement_sequence':seq,'movement_digest':md,'projected_at':'closing'})
        for d in r['deltas']:after['activity'].append({'movement_sequence':seq,'beneficiary_id':d['beneficiaryId'],'delta_minor':d['minorDelta']})
    after['totals']=[{'beneficiary_id':a,'amount_minor':n} for a,n in p['proposedBalances'].items()]
    receipt={'status':'hypothetical_batch_recorded','admissionDigest':jr.digest(packet),'planDigest':packet['planDigest'],'permitId':permit,'movementCount':sum(i['valuation_digest'] is not None for i in items),'globalMinor':p['globalAfterMinor'],'balances':p['proposedBalances'],'earned':False,'publicationAuthorized':False}
    return before,after,packet,permit,items,receipt

class AtomicReference(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bundle=bundle_fixture();cls.snapshot=snapshot_fixture(cls.bundle);cls.effects=[r['effectDigest'] for r in jr.exact_json(cls.bundle['wire'])['rows']];cls.packet=signed_request(cls.bundle,cls.snapshot,cls.effects[:1]);cls.args=fixture_exports(cls.packet,cls.snapshot)
    def test_exact_three_movements(self):
        r=atomic.verify_posted(*self.args);self.assertEqual((r['newEconomicMovements'],r['scopeRows'],r['effectiveIntervals'],r['totalMinor']),(3,4,3,2234))
    def test_all_exclusion_subsets(self):
        for n in range(1,5):
            for subset in combinations(self.effects,n):
                p=signed_request(self.bundle,self.snapshot,subset);r=atomic.verify_posted(*fixture_exports(p,self.snapshot));self.assertEqual(r['totalMinor'],p['plan']['globalAfterMinor'])
    def test_identical_unit_supersession(self):
        p=signed_request(self.bundle,self.snapshot,self.effects[:2]);items=atomic.expected_items(p,'fixture:atomic-current');self.assertEqual(items[2]['effective_unit'],items[0]['row_doc']['beforeUnit']);self.assertIsNone(items[0]['effective_unit']);self.assertEqual(atomic.verify_posted(*fixture_exports(p,self.snapshot))['newEconomicMovements'],2)
    def test_current_owner_debit(self):
        i=self.args[4][0];self.assertEqual([x['beneficiaryId'] for x in i['row_doc']['deltas']],['github:303','github:404']);self.assertEqual(json.loads(i['payload'])['allocations'],[]);self.assertEqual(json.loads(i['payload'])['amountMinor'],0)
    def test_original_policy_preserved(self):
        for i in self.args[4]:
            if i['payload']:self.assertEqual(json.loads(i['payload'])['policyDigest'],self.packet['plan']['policyDigest'])
    def test_zero_candidate_opens_root(self):
        for i in self.args[4][1:3]:self.assertIsNone(i['row_doc']['headMovement']);self.assertTrue(i['movement_digest'])
    def reject(self,mutator):
        args=deepcopy(self.args);mutator(args)
        with self.assertRaises(ValueError):atomic.verify_posted(*args)
    def test_partial_batch(self):self.reject(lambda a:a[1]['movements'].pop())
    def test_duplicate_movement(self):self.reject(lambda a:a[1]['movements'].append(a[1]['movements'][-1]))
    def test_altered_history(self):self.reject(lambda a:a[1]['movements'][0].update(payload='{}'))
    def test_wrong_predecessor(self):self.reject(lambda a:a[1]['movements'][-1].update(previous_movement_digest='0'*64))
    def test_wrong_payload(self):self.reject(lambda a:a[1]['movements'][-1].update(payload='{}'))
    def test_wrong_authorization(self):self.reject(lambda a:a[1]['movements'][-1]['authorization'].update(evidence_digest='0'*64))
    def test_wrong_unit(self):self.reject(lambda a:a[4][1].update(effective_unit='0'*64))
    def test_removed_historical_reservation(self):self.reject(lambda a:a[1]['units'].pop())
    def test_missing_activity(self):self.reject(lambda a:a[1]['activity'].pop())
    def test_altered_activity(self):self.reject(lambda a:a[1]['activity'][-1].update(delta_minor=1))
    def test_unprojected_movement(self):self.reject(lambda a:a[1]['outbox'][-1].update(projected_at=None))
    def test_missing_outbox(self):self.reject(lambda a:a[1]['outbox'].pop())
    def test_wrong_balance(self):self.reject(lambda a:a[1]['totals'][0].update(amount_minor=1))
    def test_forged_receipt(self):self.reject(lambda a:a[5].update(earned=True))
    def test_missing_zero_scope_member(self):self.reject(lambda a:a[4].pop())
    def test_opening_immutable(self):
        before=deepcopy(self.args);atomic.verify_posted(*self.args);self.assertEqual(before,self.args)

if __name__=='__main__':unittest.main(verbosity=2)
