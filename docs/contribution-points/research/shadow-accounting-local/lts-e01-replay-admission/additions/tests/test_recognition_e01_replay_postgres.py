"""Actual PostgreSQL 16 rehearsal. Separate branch after private reader 057.
Register one immutable nonposting plan, never stage/apply new valuations.
"""
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from threading import Barrier
import json,subprocess,unittest
import test_recognition_ownership_read_postgres as private
import test_recognition_unified_postgres as old
import test_recognition_overlap_postgres as overlap
import test_recognition_legacy_bridge_postgres as legacy
from ownership_read_test_protocol import require_error
import journal_reconcile as jr
import e01_replay_admission as replay
from test_recognition_e01_replay_reference import signed_request

W,C,S=private.W,private.C,private.S
class ReplayAdmissionPostgres(private.OwnershipReadPostgres):
 def audit(self,db,chain,pins,expected,marginal,posted,authorized,label):
  a,b,ex=super().audit(db,chain,pins,expected,marginal,posted,authorized,label)
  if label!='settled':return a,b,ex
  self.assertEqual(len(ex['movements']),56)
  snapshot=json.loads(legacy.owner_sql(db,f'select {W}.ownership_read_rehearsal({old.quote(self.read_cut)},{old.quote(self.read_pin)})'))
  self.assertEqual((len(snapshot['records']),snapshot['totalMinor']),(52,20130))
  db.psql('-c',f"set {W}.mode='shadow'",'-f',old.MIG/'060_recognition_e01_replay_admission_shadow.sql',timeout=90)
  opening=lambda:json.loads(legacy.owner_sql(db,f'select {W}.strict_journal_digest_before_e01_replay()'))['journalDigest']
  checkpoint=lambda:json.loads(legacy.owner_sql(db,f'select {W}.strict_journal_digest()'))['journalDigest']
  registry=lambda:json.loads(db.psql('-c',f"select coalesce(jsonb_agg(to_jsonb(x)),'[]'::jsonb) from {W}.e01_replay_admissions x"))
  stable=private.writer.settled.stable
  before=checkpoint();self.assertEqual(opening(),self.read_pin);self.assertEqual(registry(),[])
  def unchanged(pin=before):
   self.assertEqual(checkpoint(),pin);self.assertEqual(opening(),self.read_pin);self.assertEqual(stable(overlap.export(db)),stable(ex));self.assertEqual(self.legacy_audit(db),b)
  doc=jr.exact_json(marginal['wire']);effects=[r['effectDigest'] for r in doc['rows']]
  def prepare(excluded):return signed_request(marginal,snapshot,excluded,self.node)
  def preview(packet):
   q=','.join(old.quote(jr.canonical(packet[k]))+'::jsonb' for k in ('custody','review'))
   return json.loads(legacy.owner_sql(db,f'select {W}.e01_replay_plan({q})'))
  def pack(packet):return old.repack(packet)
  def register(packet,role=C):
   x=pack(packet);return old.call(db,role,'reserve_e01_replay_admission',(x['wire'],x['digest']))
  # Verify three qualitatively different downstream cases plus complete
  # invalidation and an already-zero record. No posting or reservation yet.
  packets=[prepare(e) for e in (effects[:1],effects[:2],effects[-1:],effects,effects[1:2])]
  for packet,amounts,total in zip(packets,([0,50,250,700],[0,0,300,700],[300,0,0,0],[0,0,0,0],[300,0,0,700]),(20130,20130,19430,19130,20130)):
   p=preview(packet);self.assertEqual(jr.canonical(p),jr.canonical(packet['plan']));self.assertEqual([r['afterMinor'] for r in p['rows']],amounts);self.assertEqual(p['globalAfterMinor'],total);self.assertTrue(replay.check_global_units(p,ex));unchanged()
  first=packets[0];competing=packets[1];r0,r1,r2,r3=first['plan']['rows']
  self.assertEqual((r1['action'],r2['action']),('open','open'));self.assertEqual(competing['plan']['rows'][2]['afterUnit'],r0['beforeUnit'])
  # The first ownership correction may belong to either positive E01 work.
  # Confirm reversal of that exact head debits its CURRENT corrected owners.
  corrected=next(r for r in snapshot['records'] if r['purposeId']==replay.PURPOSE and r['status']=='corrected')
  target=prepare([corrected['effectDigest']]);p=preview(target);self.assertEqual(jr.canonical(p),jr.canonical(target['plan']));self.assertTrue(replay.check_global_units(p,ex))
  row=next(r for r in p['rows'] if r['effectDigest']==corrected['effectDigest']);self.assertEqual(row['action'],'reverse');self.assertEqual(row['headMovement'],corrected['history'][-1]['movementDigest']);self.assertEqual(row['owners'],[s['beneficiaryId'] for s in corrected['current']['allocations']]);self.assertEqual({d['beneficiaryId']:d['minorDelta'] for d in row['deltas']},{s['beneficiaryId']:-s['minor'] for s in corrected['current']['allocations']})
  unchanged();self.assertEqual(registry(),[])
  sig=f'{W}.reserve_e01_replay_admission(text,text)';self.assertEqual(db.psql('-c',f"select has_function_privilege('{C}','{sig}','EXECUTE')"),'t')
  for role in (S,old.ACCOUNTING,old.RUNNER,'lts_recognition_snapshot_reader'):
   self.assertEqual(db.psql('-c',f"select has_function_privilege('{role}','{sig}','EXECUTE')"),'f')
   with self.assertRaises(subprocess.CalledProcessError) as err:register(first,role)
   self.assertIn('permission denied',err.exception.stderr);unchanged()
  for mutate in (lambda p:p['rows'].pop(1),lambda p:p['rows'][1].update(afterInterval=[1000,800]),lambda p:p['rows'][2].update(overlappingOriginalReservations=[]),lambda p:p['rows'][0].update(headMovement='0'*64),lambda p:p['rows'][1]['afterAllocations'][0].update(beneficiaryId='github:999'),lambda p:p.update(globalAfterMinor=1),lambda p:p.update(postingAuthorized=True)):
   bad=deepcopy(first);mutate(bad['plan']);bad['planDigest']=jr.digest(bad['plan']);require_error(self,lambda:register(bad),'E01 exact replay plan differs');unchanged()
  stale=deepcopy(first);stale['custody']['body']['journalDigest']='0'*64;require_error(self,lambda:register(stale),'E01 replay stale opening checkpoint');unchanged()
  wrong=deepcopy(first);wrong['review']['body']['invalidations'][0]['measurementDigest']='0'*64;require_error(self,lambda:register(wrong),'E01 invalidation comparison binding differs');unchanged()
  self.assertEqual(registry(),[])
  # A real transaction abort after the valid insert must leave no reservation.
  x=pack(first);out=db.psql('-c',f"begin; set local role {C}; set local {W}.mode='shadow'; select {W}.reserve_e01_replay_admission({old.quote(x['wire'])},{old.quote(x['digest'])}); rollback;",timeout=90)
  self.assertEqual(out,'t');self.assertEqual(registry(),[]);unchanged()
  # Concurrent duplicate registration, then a different valid scope plan.
  barrier=Barrier(2,timeout=30)
  def concurrent(_):barrier.wait();return register(first)
  with ThreadPoolExecutor(max_workers=2) as pool:self.assertEqual(sorted(pool.map(concurrent,range(2))),['f','t'])
  pin=checkpoint();self.assertNotEqual(pin,before);self.assertEqual(register(first),'f');require_error(self,lambda:register(competing),'E01 scope already has a competing replay admission')
  expected_registry=[{'scope_digest':first['plan']['scopeDigest'],'digest':x['digest'],'wire':x['wire'],'marginal_cut':marginal['digest'],'active_cut':self.read_cut,'opening_checkpoint':self.read_pin,'plan_digest':first['planDigest']}]
  self.assertEqual(registry(),expected_registry);unchanged(pin)
  # Custody table is append-only, and the admission does not grant the
  # existing scorer a route to post an originally zero-value candidate.
  require_error(self,lambda:legacy.owner_sql(db,f"update {W}.e01_replay_admissions set plan_digest='{'0'*64}'"),'E01 replay admission is immutable')
  z=r1;sample={'policyId':'lts-e01-marginal-shadow','policyRevision':'fixture-e01-marginal-v1','policyDigest':first['plan']['policyDigest'],'ruleId':'e01-marginal-cumulative-v1','workId':z['workId'],'purposeId':replay.PURPOSE,'band':'marginal','amountMinor':z['afterMinor'],'evidenceDigest':z['sourceDigest'],'achievementDigest':z['effectDigest'],'newUnits':[z['afterUnit']],'allocations':z['afterAllocations']};raw=jr.canonical(sample)
  with self.assertRaises(subprocess.CalledProcessError):old.call(db,S,'record_valuation',(raw,jr.hash_text(raw),None))
  self.check_rotation_fence(db,self.read_cut,checkpoint)
  self.assertEqual(db.psql('-c','select count(*) from lts_recognition_delta.cuts'),'0');self.assertEqual(db.psql('-c','select withdrawn from lts_recognition_projection.publication where singleton'),'t')
  unchanged(pin);self.assertEqual(registry(),expected_registry);self.replay_db=db;self.replay_packet=x;self.replay_registry=expected_registry
  print('E01_REPLAY_ADMISSION_OK '+jr.canonical({'records':52,'movements':56,'scopeRows':len(first['plan']['rows']),'beforeMinor':[r['beforeMinor'] for r in first['plan']['rows']],'proposedMinor':[r['afterMinor'] for r in first['plan']['rows']],'actualGlobalMinor':20130,'proposedGlobalMinor':first['plan']['globalAfterMinor'],'newlyPositive':2,'reservedPlans':1,'newEconomicMovements':0,'openingCheckpoint':self.read_pin,'admissionDigest':x['digest'],'earned':False,'postingAuthorized':False}),flush=True)
  return a,b,ex
 def test_all_family_originals_and_protected_legacy_cross_successor(self):
  super().test_all_family_originals_and_protected_legacy_cross_successor()
  x=self.replay_packet
  require_error(self,lambda:old.call(self.replay_db,C,'reserve_e01_replay_admission',(x['wire'],x['digest'])),'revision requires active overlapping custody')
  self.assertEqual(json.loads(self.replay_db.psql('-c',f"select coalesce(jsonb_agg(to_jsonb(x)),'[]'::jsonb) from {W}.e01_replay_admissions x")),self.replay_registry)
  print('E01_REPLAY_ADMISSION_WITHDRAWAL_OK',flush=True)

if __name__=='__main__':unittest.main(testRunner=unittest.TextTestRunner(verbosity=2,resultclass=old.Result))
