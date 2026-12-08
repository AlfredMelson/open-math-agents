"""Real PostgreSQL shadow rehearsal: replay is one all-or-none journal transaction."""
from concurrent.futures import ThreadPoolExecutor
from threading import Barrier
import json,subprocess,unittest
import test_recognition_e01_replay_postgres as admission
import test_recognition_ownership_read_postgres as private
import test_recognition_unified_postgres as old
import test_recognition_overlap_postgres as overlap
import test_recognition_legacy_bridge_postgres as legacy
from ownership_read_test_protocol import require_error
import journal_reconcile as jr
import e01_atomic_reconcile as atomic
W,C,S=admission.W,admission.C,admission.S

class AtomicReplayPostgres(admission.ReplayAdmissionPostgres):
 def audit(self,db,chain,pins,expected,marginal,posted,authorized,label):
  a,b,ex=super().audit(db,chain,pins,expected,marginal,posted,authorized,label)
  if label!='settled':return a,b,ex
  packet=jr.exact_json(self.replay_packet['wire']);ad=self.replay_packet['digest'];pd=packet['planDigest'];self.assertEqual(jr.digest(packet),ad)
  self.assertEqual(len(ex['movements']),56)
  db.psql('-c',f"set {W}.mode='shadow'",'-f',old.MIG/'061_recognition_e01_atomic_replay_shadow.sql',timeout=90)
  checkpoint=lambda:json.loads(legacy.owner_sql(db,f'select {W}.strict_journal_digest()'))['journalDigest']
  rows=lambda t:json.loads(db.psql('-c',f"select coalesce(jsonb_agg(to_jsonb(x)),'[]'::jsonb) from {W}.{t} x"))
  stable=private.writer.settled.stable
  def unchanged(pin):
   self.assertEqual(checkpoint(),pin);self.assertEqual(stable(overlap.export(db)),stable(ex));self.assertEqual(rows('e01_replay_items'),[]);self.assertEqual(rows('e01_replay_context'),[]);self.assertEqual(rows('e01_replay_receipts'),[]);self.assertEqual(self.legacy_audit(db),b)
  def approve(event,expiry=old.EXPIRY,role=old.ACCOUNTING,plan=pd):return old.call(db,role,'approve_e01_replay',(event,ad,plan,expiry))
  def apply(event,role=old.RUNNER):return json.loads(old.call(db,role,'apply_e01_replay',(event,)))
  def revoke(event,role=C):return old.call(db,role,'revoke_e01_replay',(event,jr.digest('synthetic permit revocation')))
  pin=checkpoint();unchanged(pin)
  for name,signature,allowed in [('approve','approve_e01_replay(text,text,text,timestamp with time zone)',old.ACCOUNTING),('apply','apply_e01_replay(text)',old.RUNNER),('revoke','revoke_e01_replay(text,text)',C)]:
   for role in (C,S,old.ACCOUNTING,old.RUNNER,'lts_recognition_snapshot_reader'):
    self.assertEqual(db.psql('-c',f"select has_function_privilege('{role}','{W}.{signature}','EXECUTE')"),'t' if role==allowed else 'f')
  for role in (C,S,old.RUNNER):
   with self.assertRaises(subprocess.CalledProcessError) as err:approve('fixture:atomic-unauthorized',role=role)
   self.assertIn('permission denied',err.exception.stderr)
  require_error(self,lambda:approve('fixture:atomic-wrong-plan',plan='0'*64),'E01 unavailable or stale batch admission');unchanged(pin)
  require_error(self,lambda:apply('fixture:atomic-missing'),'E01 batch permit missing');unchanged(pin)
  expired='fixture:atomic-expired';revoked='fixture:atomic-revoked';current='fixture:atomic-current'
  self.assertEqual(approve(expired,'2000-01-01T00:00:00Z'),'t');pin=checkpoint();require_error(self,lambda:apply(expired),'E01 batch permit stale or revoked');unchanged(pin)
  self.assertEqual(approve(revoked),'t');self.assertEqual(revoke(revoked),'t');self.assertEqual(revoke(revoked),'f');pin=checkpoint();require_error(self,lambda:apply(revoked),'E01 batch permit stale or revoked');unchanged(pin)
  self.assertEqual(approve(current),'t');self.assertEqual(approve(current),'f');pin=checkpoint();require_error(self,lambda:approve(current,'2098-01-01T00:00:00Z'),'E01 conflicting batch permit');require_error(self,lambda:apply(expired),'E01 batch permit stale or revoked');unchanged(pin)
  for role in (C,S,old.ACCOUNTING):
   with self.assertRaises(subprocess.CalledProcessError) as err:apply(current,role)
   self.assertIn('permission denied',err.exception.stderr);unchanged(pin)
  # Without the private execution context the old scorer may not stage a
  # zero-to-positive result or create a standalone movement for this plan.
  items=atomic.expected_items(packet,current);changed=[i for i in items if i['valuation_digest']];self.assertEqual(len(changed),3)
  for i in changed:
   with self.assertRaises(subprocess.CalledProcessError):old.call(db,S,'record_valuation',(i['payload'],i['valuation_digest'],i['row_doc']['headMovement']))
   unchanged(pin)
  # Explicit transaction rollback after the whole real journal + projection.
  call=f'select {W}.apply_e01_replay({old.quote(current)})'
  result=db.psql('-c',f"begin; set local role {old.RUNNER}; set local {W}.mode='shadow'; {call}; rollback;",timeout=90)
  self.assertEqual(json.loads(result)['status'],'hypothetical_batch_recorded');unchanged(pin)
  # Fail on the THIRD real movement after two inserts. This extra owner-only
  # test trigger is created and rolled back within the failing transaction;
  # it does not disable or replace any existing trigger.
  doomed=changed[-1]['movement_digest'];fault=f"""begin; set local {W}.mode='shadow';
    create function {W}.fixture_e01_third_movement_fault() returns trigger language plpgsql as $fault$ begin
     if new.digest='{doomed}' then raise exception 'E01 synthetic third movement failure';end if;return new;end $fault$;
    create trigger zzzzzz_e01_fixture_fault before insert on {W}.movements for each row execute function {W}.fixture_e01_third_movement_fault();
    set local role {old.RUNNER}; {call}; commit;"""
  require_error(self,lambda:db.psql('-c',fault,timeout=90),'E01 synthetic third movement failure');unchanged(pin)
  self.assertEqual(db.psql('-c',f"select count(*) from pg_trigger where tgname='zzzzzz_e01_fixture_fault'"),'0')
  # The real projector also belongs to this transaction; a failure there
  # must roll back all earlier movements. Force the actual activity INSERT
  # to fail, not the preflight or a mocked projection result.
  fault=f"""begin; set local {W}.mode='shadow';
    create function {W}.fixture_e01_projection_fault() returns trigger language plpgsql as $fault$ begin raise exception 'E01 synthetic projection failure';end $fault$;
    create trigger e01_fixture_projection_fault before insert on lts_recognition_projection.beneficiary_activity for each statement execute function {W}.fixture_e01_projection_fault();
    set local role {old.RUNNER}; {call}; commit;"""
  require_error(self,lambda:db.psql('-c',fault,timeout=90),'E01 synthetic projection failure');unchanged(pin)
  self.assertEqual(db.psql('-c',"select count(*) from pg_trigger where tgname='e01_fixture_projection_fault'"),'0')
  barrier=Barrier(2,timeout=30)
  def run(_):barrier.wait();return apply(current)
  with ThreadPoolExecutor(max_workers=2) as pool:out=list(pool.map(run,range(2)))
  self.assertEqual(sorted(r['status'] for r in out),['exact_replay','hypothetical_batch_recorded']);receipt=next(r for r in out if r['status']=='hypothetical_batch_recorded');self.assertEqual(next(r for r in out if r['status']=='exact_replay'),{**receipt,'status':'exact_replay'})
  closing=overlap.export(db);self.assertNotEqual(checkpoint(),pin);self.assertEqual(rows('e01_replay_context'),[]);self.assertEqual(rows('e01_replay_receipts'),[{'admission_digest':ad,'permit_id':current,'receipt':receipt}]);actual=atomic.verify_posted(ex,closing,packet,current,rows('e01_replay_items'),receipt)
  self.assertEqual((actual['movements'],actual['newEconomicMovements'],actual['scopeRows'],actual['effectiveIntervals'],actual['totalMinor']),(59,3,4,3,20130));self.assertEqual(self.project(db),0);self.assertEqual(self.legacy_audit(db),b)
  pin=checkpoint();self.assertEqual(apply(current),{**receipt,'status':'exact_replay'});require_error(self,lambda:apply(revoked),'E01 batch already posted by another permit');require_error(self,lambda:approve('fixture:atomic-after'),'E01 unavailable or stale batch admission');require_error(self,lambda:revoke(current),'E01 batch revocation unavailable')
  require_error(self,lambda:legacy.owner_sql(db,f'update {W}.e01_replay_items set ordinal=99 where ordinal=1'),'E01 replay admission is immutable')
  for i in changed:
   with self.assertRaises(subprocess.CalledProcessError):old.call(db,old.ACCOUNTING,'authorize_shadow',('fixture:individual-replay-'+i['valuation_digest'],i['valuation_digest'],i['accounting_digest'],'complete','clear',i['row_doc']['headMovement'],old.EXPIRY))
  self.assertEqual(checkpoint(),pin);self.assertEqual(stable(overlap.export(db)),stable(closing));self.assertEqual(db.psql('-c','select count(*) from lts_recognition_delta.cuts'),'0');self.assertEqual(db.psql('-c','select withdrawn from lts_recognition_projection.publication where singleton'),'t')
  self.check_rotation_fence(db,self.read_cut,checkpoint)
  print('E01_ATOMIC_REPLAY_OK '+jr.canonical(actual),flush=True)
  return a,b,closing

if __name__=='__main__':unittest.main(testRunner=unittest.TextTestRunner(verbosity=2,resultclass=old.Result))
