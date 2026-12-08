"""Independent read tests over the same signed and reconciled atomic fixtures."""
from copy import deepcopy
from itertools import combinations
import unittest
from test_recognition_e01_replay_reference import bundle_fixture,snapshot_fixture,signed_request,jr
from test_recognition_e01_atomic_reference import fixture_exports
import e01_replay_read_reconcile as rr


def args_for(bundle,snapshot,packet):
    before,after,p,permit,items,receipt=fixture_exports(packet,snapshot)
    for ob in before['outbox']+after['outbox']:ob['recorded_at']='2026-01-02T03:04:05.123456+00:00'
    return snapshot,before,after,p,permit,items,receipt,bundle,jr.digest('closing checkpoint')

class ReplayReadReference(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bundle=bundle_fixture();cls.opening=snapshot_fixture(cls.bundle);cls.effects=[r['effectDigest'] for r in jr.exact_json(cls.bundle['wire'])['rows']]
        cls.packet=signed_request(cls.bundle,cls.opening,cls.effects[:1]);cls.args=args_for(cls.bundle,cls.opening,cls.packet);cls.expected=rr.expected_snapshot(*cls.args)
    def work(self,ordinal):
        key=self.packet['plan']['rows'][ordinal]['workId'];return next(r for r in self.expected['records'] if r['workId']==key)
    def test_retained_insertion_order_wire(self):self.assertEqual(rr.read_retained_wire('{"z":1,"a":2}'),{'z':1,'a':2})
    def test_reject_duplicate_retained_wire(self):
        with self.assertRaises(ValueError):rr.read_retained_wire('{"z":1,"z":2}')
    def test_reject_noninteger_retained_wire(self):
        with self.assertRaises(ValueError):rr.read_retained_wire('{"z":1.0}')
    def test_exact_record_census(self):self.assertEqual((len(self.expected['records']),sum(len(r['history']) for r in self.expected['records']),self.expected['totalMinor']),(5,7,2234))
    def test_zero_is_not_missing(self):
        r=self.work(0);self.assertEqual((r['status'],r['current']['amountMinor'],r['current']['allocations']),('reversed',0,[]));self.assertEqual(len(r['history']),3)
    def test_new_roots(self):
        for n,amount in ((1,50),(2,250)):
            r=self.work(n);self.assertEqual(r['current']['amountMinor'],amount);self.assertEqual(len(r['history']),1);self.assertIsNone(r['history'][0]['previousMovementDigest']);self.assertEqual(r['sourceCutDigest'],self.packet['plan']['marginalCutDigest']);self.assertEqual(r['capturedAt'],'2026-01-02T03:04:05Z')
    def test_retained_record_unchanged(self):self.assertEqual(self.work(3),next(r for r in self.opening['records'] if r['workId']==self.work(3)['workId']))
    def test_unrelated_preserved(self):self.assertEqual([r for r in self.expected['records'] if r['purposeId']!='e01:marginal-shortening-shadow'],[r for r in self.opening['records'] if r['purposeId']!='e01:marginal-shortening-shadow'])
    def test_history_current_distinct(self):
        r=self.work(0)
        for actor in ('github:101','github:202','github:303','github:404'):
            self.assertNotIn(r,rr.scoped_records(self.expected,current_actor=actor));self.assertIn(r,rr.scoped_records(self.expected,historical_actor=actor))
    def test_no_mutation(self):
        args=deepcopy(self.args);rr.expected_snapshot(*self.args);self.assertEqual(args,self.args)
    def test_no_earned_or_authority(self):self.assertFalse(self.expected['earned']);self.assertFalse(self.expected['publicationAuthorized']);self.assertTrue(all(not r['earned'] for r in self.expected['records']))
    def test_all_exclusion_subsets(self):
        for n in range(1,5):
            for subset in combinations(self.effects,n):
                p=signed_request(self.bundle,self.opening,subset);r=rr.expected_snapshot(*args_for(self.bundle,self.opening,p));self.assertEqual(r['totalMinor'],p['plan']['globalAfterMinor']);self.assertEqual(len(r['records']),len(self.opening['records'])+p['plan']['newlyPositive']);self.assertEqual(len(r['replay']['rows']),4)
    def reject(self,mutator):
        candidate=deepcopy(self.expected);mutator(candidate)
        with self.assertRaisesRegex(ValueError,'replay read differs'):rr.verify_candidate(candidate,self.expected)
    def test_missing_reversal(self):self.reject(lambda r:r['records'].remove(next(x for x in r['records'] if x['status']=='reversed')))
    def test_wrong_reversal_allocation(self):self.reject(lambda r:next(x for x in r['records'] if x['status']=='reversed')['current'].update(allocations=[{'beneficiaryId':'github:303','minor':1}]))
    def test_missing_historical_revision(self):self.reject(lambda r:next(x for x in r['records'] if x['status']=='reversed')['history'].pop(1))
    def test_forged_current_points(self):self.reject(lambda r:r['records'][0]['current'].update(amountMinor=1))
    def test_missing_scope_row(self):self.reject(lambda r:r['replay']['rows'].pop())
    def test_changed_interval(self):self.reject(lambda r:r['replay']['rows'][1].update(afterUnit='0'*64))
    def test_changed_receipt_binding(self):self.reject(lambda r:r['replay'].update(admissionDigest='0'*64))
    def test_changed_balance(self):self.reject(lambda r:r['balances'].update({'github:101':1}))
    def test_false_earned_claim(self):self.reject(lambda r:r.update(earned=True))
    def test_false_publication_claim(self):self.reject(lambda r:r.update(publicationAuthorized=True))
    def test_reject_forged_opening(self):
        a=deepcopy(self.args);a[0]['records'][0]['history'][0]['valuation']['amountMinor']=1
        with self.assertRaisesRegex(ValueError,'opening snapshot differs'):rr.expected_snapshot(*a)
    def test_reject_wrong_bundle(self):
        a=deepcopy(self.args);a[7]['digest']='0'*64
        with self.assertRaisesRegex(ValueError,'marginal source differs'):rr.expected_snapshot(*a)
    def test_reject_partial_journal(self):
        a=deepcopy(self.args);a[2]['movements'].pop()
        with self.assertRaises(ValueError):rr.expected_snapshot(*a)
    def test_reject_projection_mismatch(self):
        a=deepcopy(self.args);a[2]['activity'][-1]['delta_minor']+=1
        with self.assertRaises(ValueError):rr.expected_snapshot(*a)

if __name__=='__main__':unittest.main(verbosity=2)
