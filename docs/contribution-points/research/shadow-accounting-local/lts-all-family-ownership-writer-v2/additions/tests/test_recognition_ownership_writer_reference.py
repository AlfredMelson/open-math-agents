from copy import deepcopy
from pathlib import Path
import sys,unittest,json
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts/recognition-expansion'))
import all_family_correction_preflight as af
import ownership_writer_reconcile as wr
from test_recognition_all_family_correction_preflight import fixture,signed_plans

class OwnershipWriterReference(unittest.TestCase):
 @classmethod
 def setUpClass(cls):
  entries,expected,ex=fixture();cls.opening=af.opening_items(entries,expected,ex)
  cls.requests=[{**x,'beneficiaries':['github:303','github:404']} for x in cls.opening['items'].values()];cls.packets=signed_plans(cls.requests)
  cls.exp,cls.rows=wr.expected_postings(cls.opening,cls.requests,cls.packets)
  ex['outbox']=[{'movement_sequence':m['sequence'],'movement_digest':m['digest'],'projected_at':'fixture'} for m in ex['movements']];ex['priority_pins']=[];ex['overlap_links']=[];cls.before=ex;cls.after=deepcopy(ex);cls.registry=[];cls.bindings=[];cls.deltas=[]
  for i,r in enumerate(cls.rows,5):
   a={'id':r['event'],'valuation_digest':r['valuationDigest'],'evidence_digest':r['accountingDigest'],'coverage':'complete','overlap':'clear','previous_movement_digest':r['previous']}
   cls.after['movements'].append({'sequence':i,'digest':r['movementDigest'],'valuation_digest':r['valuationDigest'],'work_id':r['workId'],'purpose_id':r['purposeId'],'payload':r['payload'],'previous_movement_digest':r['previous'],'scorer_previous':r['previous'],'authorization':a})
   cls.after['outbox'].append({'movement_sequence':i,'movement_digest':r['movementDigest'],'projected_at':'fixture'})
   cls.registry.append({'digest':r['digest'],'wire':r['wire'],'valuation_digest':r['valuationDigest'],'payload':r['payload'],'accounting_digest':r['accountingDigest'],'work_id':r['workId'],'purpose_id':r['purposeId'],'original_movement':r['previous'],'original_valuation':r['originalValuation']});cls.bindings.append({'authorization_id':r['event'],'revision_digest':r['digest']})
   for d in r['deltas']:
    cls.after['activity'].append({'movement_sequence':i,'beneficiary_id':d['beneficiaryId'],'delta_minor':d['minorDelta']});cls.deltas.append({'movement_digest':r['movementDigest'],'beneficiary_id':d['beneficiaryId'],'entitlement_id':d['entitlementId'],'delta_minor':d['minorDelta'],'earned':False})
  cls.after['totals']=[{'beneficiary_id':k,'amount_minor':v} for k,v in cls.exp['balances'].items()]+[{'beneficiary_id':'github:101','amount_minor':0}]
 def check(self,after=None,registry=None,bindings=None,deltas=None):return wr.audit_posted(self.before,self.after if after is None else after,self.opening,self.requests,self.packets,self.registry if registry is None else registry,self.bindings if bindings is None else bindings,self.deltas if deltas is None else deltas)
 def reject(self,field,mutate,reason):
  x=deepcopy(self.after);mutate(x[field]);
  with self.assertRaisesRegex(ValueError,reason):self.check(after=x)
 def test_valid(self):
  x=self.check();self.assertEqual((x['movements'],x['correctedWorks'],x['totalMinor']),(8,4,1200));self.assertFalse(x['earned']);self.assertFalse(x['publicationQualified'])
 def test_original_changed(self):self.reject('movements',lambda x:x[0].update(payload='{}'),'original journal changed')
 def test_missing_revision(self):self.reject('movements',lambda x:x.pop(),'missing or extra')
 def test_duplicate_revision(self):self.reject('movements',lambda x:x.append(x[-1]),'duplicate closing movement')
 def test_wrong_parent(self):self.reject('movements',lambda x:x[-1].update(previous_movement_digest='x'),'correction lineage')
 def test_forged_authorization(self):self.reject('movements',lambda x:x[-1]['authorization'].update(evidence_digest='x'),'authorization differs')
 def test_removed_reservation(self):self.reject('reserved_units',lambda x:x.pop(),'reserved_units changed')
 def test_unprojected_outbox(self):self.reject('outbox',lambda x:x[-1].update(projected_at=None),'outbox coverage')
 def test_original_outbox_changed(self):self.reject('outbox',lambda x:x[0].update(projected_at='forged'),'original outbox changed')
 def test_wrong_activity(self):self.reject('activity',lambda x:x[-1].update(delta_minor=0),'projection activity')
 def test_wrong_balance(self):self.reject('totals',lambda x:x[0].update(amount_minor=999),'projected balances')
 def test_forged_registry(self):
  x=deepcopy(self.registry);x[-1]['payload']='{}'
  with self.assertRaisesRegex(ValueError,'durable custody differs'):self.check(registry=x)
 def test_missing_binding(self):
  with self.assertRaisesRegex(ValueError,'authorization differs'):self.check(bindings=self.bindings[:-1])
 def test_wrong_delta(self):
  x=deepcopy(self.deltas);x[-1]['delta_minor']+=1
  with self.assertRaisesRegex(ValueError,'journal correction deltas'):self.check(deltas=x)
 def test_changed_entitlement(self):
  x=deepcopy(self.deltas);x[-1]['entitlement_id']='0'*64
  with self.assertRaisesRegex(ValueError,'journal correction deltas'):self.check(deltas=x)

if __name__=='__main__':unittest.main(verbosity=2)
