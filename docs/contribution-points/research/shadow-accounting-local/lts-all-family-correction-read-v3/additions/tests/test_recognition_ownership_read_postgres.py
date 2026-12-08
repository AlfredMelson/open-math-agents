"""Additional private real-DB read rehearsal after the exact 056 writer audit.
No native route, publication certificate, ACL grant or changes to the writer.
"""
from copy import deepcopy
import json,subprocess,unittest
import test_recognition_ownership_writer_postgres as writer
import test_recognition_unified_postgres as old
import test_recognition_overlap_postgres as overlap
import test_recognition_legacy_bridge_postgres as legacy
import journal_reconcile as jr
import ownership_read_reconcile as rr
from ownership_read_test_protocol import pending_corrections,require_error
W=writer.W;C=writer.C;S=writer.S

class OwnershipReadPostgres(writer.OwnershipWriterPostgres):
 def project(self,db):
  # The inherited 056 writer calls self.project(db) immediately after all
  # four corrections commit. Exercise the genuine gap BEFORE that call,
  # without editing any completed outbox membership or disabling triggers.
  cut=getattr(self,'_pending_read_cut',None)
  if cut is not None and not self._pending_read_verified:
   before=overlap.export(db);pending=pending_corrections(before,cut)
   self.assertEqual(len(pending),4)
   self.assertEqual(db.psql('-c','select lts_recognition_delta.atomic_membership_available()'),'t')
   db.psql('-c',f"set {W}.mode='shadow'",'-f',old.MIG/'057_recognition_ownership_read_rehearsal.sql',timeout=90)
   checkpoint=lambda:json.loads(legacy.owner_sql(db,f'select {W}.strict_journal_digest()'))['journalDigest']
   pin=checkpoint()
   require_error(self,lambda:legacy.owner_sql(db,f'select {W}.ownership_read_rehearsal({old.quote(cut)},{old.quote(pin)})'),
                 'ownership read incomplete or unsupported journal')
   self.assertEqual(checkpoint(),pin)
   self.assertEqual(writer.settled.stable(overlap.export(db)),writer.settled.stable(before))
   self.assertEqual(db.psql('-c','select lts_recognition_delta.atomic_membership_available()'),'t')
   self._pending_read_pin=pin;self._pending_read_verified=True
   print('OWNERSHIP_PRIVATE_READ_NATURAL_GAP_REJECTED '+jr.canonical({'unprojectedCorrections':4,'checkpoint':pin,'earned':False}),flush=True)
  return super().project(db)
 def audit(self,db,chain,pins,expected,marginal,posted,authorized,label):
  if label=='settled':
   self._pending_read_cut=chain[-1]['digest'];self._pending_read_verified=False
  try:a,b,ex=super().audit(db,chain,pins,expected,marginal,posted,authorized,label)
  finally:self._pending_read_cut=None
  if label!='settled':return a,b,ex
  # The parent runs the exact 056 scenario and independently reconciles all
  # 56 movements and all four registered/posted corrections before this hook.
  self.assertEqual(len(ex['movements']),56)
  self.assertTrue(self._pending_read_verified,'natural pre-projection reader test never executed')
  checkpoint=lambda:json.loads(legacy.owner_sql(db,f'select {W}.strict_journal_digest()'))['journalDigest']
  export_rows=lambda t:json.loads(db.psql('-c',f"select coalesce(jsonb_agg(to_jsonb(x)),'[]'::jsonb) from {W}.{t} x"))
  cut=ex['active_cut'];pin=checkpoint();self.read_db=db;self.read_cut=cut;self.read_pin=pin
  # The strict pin excludes projection timestamps: the exact same pin that
  # failed on genuine pending work must now succeed after normal projection.
  self.assertEqual(pin,self._pending_read_pin)
  self.assertTrue(all(o['projected_at'] is not None for o in ex['outbox']))
  def sql(cut,pin):return f'select {W}.ownership_read_rehearsal({old.quote(cut)},{old.quote(pin)})'
  read=lambda c=cut,p=pin:json.loads(legacy.owner_sql(db,sql(c,p)))
  entries=[e for c in chain for e in overlap.rows(c)]
  expected_read=rr.expected_snapshot(entries,expected,ex,export_rows('ownership_revisions'),export_rows('ownership_revision_authorizations'),pin)
  actual=rr.verify_candidate(read(),expected_read);self.assertEqual(read(),actual)
  records=actual['records'];corrected=[r for r in records if r['status']=='corrected'];unrelated=[r for r in records if r['status']=='recognized']
  self.assertEqual((len(records),len(corrected),len(unrelated),actual['totalMinor']),(52,4,48,20130));self.assertFalse(actual['earned']);self.assertFalse(actual['publicationAuthorized'])
  for r in corrected:
   self.assertEqual(len(r['history']),2);old_value=r['history'][0]['valuation'];new_value=r['history'][1]['valuation'];self.assertEqual(r['current'],new_value);self.assertEqual(old_value['amountMinor'],new_value['amountMinor'])
   old_actors={s['beneficiaryId'] for s in old_value['allocations']};new_actors={s['beneficiaryId'] for s in new_value['allocations']};self.assertTrue(old_actors-new_actors);self.assertTrue(new_actors-old_actors)
   for actor in old_actors-new_actors:
    self.assertNotIn(r,rr.scoped_records(actual,current_actor=actor));self.assertIn(r,rr.scoped_records(actual,historical_actor=actor))
   for actor in new_actors:self.assertIn(r,rr.scoped_records(actual,current_actor=actor))
   self.assertEqual(rr.scoped_records(actual,work=r['workId']),[r]);self.assertIn(r,rr.scoped_records(actual,target=r['targetId']))
  for r in unrelated:self.assertEqual(r['history'][0]['valuation'],r['current']);self.assertEqual(len(r['history']),1)
  # Stale/forged pins do not read anything. No roles are granted access.
  for c,p,error in [('0'*64,pin,'unavailable custody'),(cut,'0'*64,'stale checkpoint')]:
   require_error(self,lambda:read(c,p),'ownership read '+error)
  signature=f'{W}.ownership_read_rehearsal(text,text)'
  for role in (C,S,old.ACCOUNTING,old.RUNNER,'lts_recognition_snapshot_reader'):
   self.assertEqual(db.psql('-c',f"select has_function_privilege('{role}','{signature}','EXECUTE')"),'f')
   with self.assertRaises(subprocess.CalledProcessError) as err:old.call(db,role,'ownership_read_rehearsal',(cut,pin))
   # Some roles are also denied schema USAGE, an equally valid denial.
   self.assertIn('permission denied',err.exception.stderr)
  # A separate negative test verifies the exact immutable-membership guard.
  # No reader call is bundled with it: that call cannot be reached on failure.
  require_error(self,lambda:legacy.owner_sql(db,f"update lts_recognition_projection.outbox set projected_at=null where movement_sequence=(select min(sequence) from {W}.movements)"),
                'completed projection membership is immutable')
  self.assertEqual(db.psql('-c','select lts_recognition_delta.atomic_membership_available()'),'t')
  self.assertEqual(checkpoint(),pin);self.assertEqual(read(),actual)
  self.assertEqual(writer.settled.stable(overlap.export(db)),writer.settled.stable(ex))
  print('OWNERSHIP_PRIVATE_READ_IMMUTABLE_MEMBERSHIP_OK',flush=True)
  # Exercise the exact final projection reconciliation that was ambiguous in V1.
  # Activity is derived state, so these changes do not alter the strict pin.
  # Each deliberately corrupted transaction must fail and roll back.
  activity='lts_recognition_projection.beneficiary_activity'
  first=f'(movement_sequence,beneficiary_id)=(select movement_sequence,beneficiary_id from {activity} order by movement_sequence,beneficiary_id limit 1)'
  extra_actor='github:999999999999999999'
  self.assertEqual(db.psql('-c',f"select count(*) from {activity} where beneficiary_id='{extra_actor}'"),'0')
  for mutation in (f'update {activity} set delta_minor=delta_minor+case when delta_minor=-1 then -1 else 1 end where {first}',
                   f'delete from {activity} where {first}',
                   f"insert into {activity}(beneficiary_id,movement_sequence,delta_minor) select '{extra_actor}',min(movement_sequence),1 from {activity}"):
   require_error(self,lambda:legacy.owner_sql(db,f'{mutation}; {sql(cut,pin)}'),
                 'ownership read projection differs')
   self.assertEqual(checkpoint(),pin);self.assertEqual(read(),actual)
   self.assertEqual(writer.settled.stable(overlap.export(db)),writer.settled.stable(ex))
  # Publication and rotation restrictions are still active after installing
  # the private read helper. The original freeze is NOT lifted.
  self.assertEqual(db.psql('-c','select count(*) from lts_recognition_delta.cuts'),'0')
  self.assertEqual(db.psql('-c','select withdrawn from lts_recognition_projection.publication where singleton'),'t')
  with self.assertRaises(subprocess.CalledProcessError) as err:legacy.owner_sql(db,'insert into lts_recognition_delta.cuts default values')
  self.assertIn('ownership correction reader not qualified',err.exception.stderr)
  self.check_rotation_fence(db,cut,checkpoint)
  self.assertEqual(checkpoint(),pin);self.assertEqual(writer.settled.stable(overlap.export(db)),writer.settled.stable(ex));self.assertEqual(self.legacy_audit(db),b)
  print('ALL_FAMILY_OWNERSHIP_PRIVATE_READ_OK '+jr.canonical({'records':len(records),'corrected':len(corrected),'unchanged':len(unrelated),'totalMinor':actual['totalMinor'],'earned':False,'publicationAuthorized':False}),flush=True)
  return a,b,ex
 def test_all_family_originals_and_protected_legacy_cross_successor(self):
  super().test_all_family_originals_and_protected_legacy_cross_successor()
  # The inherited scenario has withdrawn the entire unified cut. Even the
  # previously valid exact pin now fails closed in this private helper.
  require_error(self,lambda:legacy.owner_sql(self.read_db,f'select {W}.ownership_read_rehearsal({old.quote(self.read_cut)},{old.quote(self.read_pin)})'),
                'ownership read unavailable custody')
  print('ALL_FAMILY_OWNERSHIP_PRIVATE_READ_WITHDRAWAL_OK',flush=True)

if __name__=='__main__':unittest.main(testRunner=unittest.TextTestRunner(verbosity=2,resultclass=old.Result))
