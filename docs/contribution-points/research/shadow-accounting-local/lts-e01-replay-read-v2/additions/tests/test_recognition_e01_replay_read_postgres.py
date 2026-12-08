"""Real PostgreSQL 16 rehearsal. Re-run the exact 061 atomic scenario,
then compare the complete private replay read to an independent oracle."""
from copy import deepcopy
from pathlib import Path
import json,subprocess,tempfile,unittest
import test_recognition_e01_atomic_postgres as atomic_test
import test_recognition_unified_postgres as old
import test_recognition_overlap_postgres as overlap
import test_recognition_legacy_bridge_postgres as legacy
from ownership_read_test_protocol import require_error
import journal_reconcile as jr
import e01_replay_read_reconcile as rr
W,C,S=atomic_test.W,atomic_test.C,atomic_test.S

class ReplayReadPostgres(atomic_test.AtomicReplayPostgres):
 def check_rotation_fence(self,db,active_cut,checkpoint):
  super().check_rotation_fence(db,active_cut,checkpoint)
  # The inherited 057 qualification invokes this at the exact successful
  # opening pin before 060. Capture it once, never a later mutated snapshot.
  if not hasattr(self,'replay_read_opening') and getattr(self,'read_cut',None)==active_cut and checkpoint()==self.read_pin:
   opening=json.loads(legacy.owner_sql(db,f'select {W}.ownership_read_rehearsal({old.quote(active_cut)},{old.quote(self.read_pin)})'))
   self.assertEqual((len(opening['records']),opening['totalMinor']),(52,20130))
   self.replay_read_opening=opening;self.replay_read_before=overlap.export(db)
 def read_replay(self,db,cut,pin,opening,*,mutation='',role=None):
  # Retain exact wire in a private SQL file; avoid OS argv size limits on
  # 52-record opening snapshots. The role and SQL are internal fixtures.
  args=','.join(map(old.quote,(cut,pin,jr.canonical(opening))))
  sql=f"begin; set local {W}.mode='shadow'; set local contribution_points_v1.mode='shadow'; set local contribution_points_v1.intake='on'; set local contribution_points_v1.recognition='on'; set local contribution_points_v1.accounting='on'; set local contribution_points_v1.projection='on'; "
  if role:sql+=f'set local role {role}; '
  if mutation:sql+=mutation+'; '
  sql+=f'select {W}.e01_replay_read_rehearsal({args}); commit;\n'
  with tempfile.TemporaryDirectory(prefix='e01-read-sql-',dir=db.path) as tmp:
   path=Path(tmp)/'read.sql';path.write_text(sql);path.chmod(0o600)
   return json.loads(db.psql('-f',path,timeout=90))
 def audit(self,db,chain,pins,expected,marginal,posted,authorized,label):
  a,b,ex=super().audit(db,chain,pins,expected,marginal,posted,authorized,label)
  if label!='settled':return a,b,ex
  self.assertTrue(hasattr(self,'replay_read_opening'),'exact opening checkpoint was not captured')
  opening=self.replay_read_opening;packet=jr.exact_json(self.replay_packet['wire']);self.assertEqual(jr.digest(opening),packet['plan']['snapshotDigest'])
  self.assertEqual(len(ex['movements']),59)
  db.psql('-c',f"set {W}.mode='shadow'",'-f',old.MIG/'062_recognition_e01_replay_read_rehearsal.sql',timeout=90)
  checkpoint=lambda:json.loads(legacy.owner_sql(db,f'select {W}.strict_journal_digest()'))['journalDigest']
  rows=lambda t:json.loads(db.psql('-c',f"select coalesce(jsonb_agg(to_jsonb(x)),'[]'::jsonb) from {W}.{t} x"))
  cut=ex['active_cut'];pin=checkpoint();self.replay_read_db=db;self.replay_read_cut=cut;self.replay_read_pin=pin
  read=lambda c=cut,p=pin,o=opening,**kw:self.read_replay(db,c,p,o,**kw)
  saved=rows('e01_replay_receipts');self.assertEqual(len(saved),1);permit=saved[0]['permit_id'];receipt=saved[0]['receipt']
  want=rr.expected_snapshot(opening,self.replay_read_before,ex,packet,permit,rows('e01_replay_items'),receipt,marginal,pin)
  actual=rr.verify_candidate(read(),want);self.assertEqual(read(),actual)
  self.assertEqual((len(actual['records']),sum(len(r['history']) for r in actual['records']),actual['totalMinor']),(54,59,20130));self.assertFalse(actual['earned']);self.assertFalse(actual['publicationAuthorized'])
  records={r['workId']:r for r in actual['records']};scope=actual['replay']['rows'];self.assertEqual(len(scope),4)
  self.assertEqual([records[r['workId']]['current']['amountMinor'] for r in scope],[0,50,250,700]);self.assertEqual(records[scope[0]['workId']]['status'],'reversed');self.assertEqual(records[scope[0]['workId']]['current']['allocations'],[])
  for actor in scope[0]['owners']:
   self.assertNotIn(records[scope[0]['workId']],rr.scoped_records(actual,current_actor=actor));self.assertIn(records[scope[0]['workId']],rr.scoped_records(actual,historical_actor=actor))
  for r in scope[1:3]:
   record=records[r['workId']];self.assertEqual(len(record['history']),1);self.assertIsNone(record['history'][0]['previousMovementDigest']);self.assertEqual(record['history'][0]['revisionDigest'],jr.digest(packet))
   for s in r['afterAllocations']:self.assertIn(record,rr.scoped_records(actual,current_actor=s['beneficiaryId']))
  old_records={r['workId']:r for r in opening['records']};self.assertEqual(sum(records[w]==r for w,r in old_records.items()),51)
  require_error(self,lambda:read(c='0'*64),'E01 read unavailable custody');require_error(self,lambda:read(p=self.read_pin),'E01 read stale checkpoint')
  forged=deepcopy(opening);forged['records'][0]['history'][0]['valuation']['amountMinor']+=1
  require_error(self,lambda:read(o=forged),'E01 read opening snapshot differs')
  signature=f'{W}.e01_replay_read_rehearsal(text,text,text)'
  for role in (C,S,old.ACCOUNTING,old.RUNNER,'lts_recognition_snapshot_reader'):
   self.assertEqual(db.psql('-c',f"select has_function_privilege('{role}','{signature}','EXECUTE')"),'f')
   with self.assertRaises(subprocess.CalledProcessError) as err:read(role=role)
   self.assertIn('permission denied',err.exception.stderr)
  # Deliberately corrupt derived activity/balance only in a failing
  # transaction; do not mutate immutable membership or disable triggers.
  activity='lts_recognition_projection.beneficiary_activity';totals='lts_recognition_projection.beneficiary_totals'
  first=f'(movement_sequence,beneficiary_id)=(select movement_sequence,beneficiary_id from {activity} order by movement_sequence,beneficiary_id limit 1)'
  extra='github:999999999999999998';self.assertEqual(db.psql('-c',f"select count(*) from {activity} where beneficiary_id='{extra}'"),'0')
  stable=atomic_test.private.writer.settled.stable
  for mutation in (f'update {activity} set delta_minor=delta_minor+case when delta_minor=-1 then -1 else 1 end where {first}',f'delete from {activity} where {first}',f"insert into {activity}(beneficiary_id,movement_sequence,delta_minor) select '{extra}',min(movement_sequence),1 from {activity}",f'update {totals} set amount_minor=amount_minor+1 where beneficiary_id=(select beneficiary_id from {totals} order by beneficiary_id limit 1)'):
   require_error(self,lambda:read(mutation=mutation),'E01 read projection differs');self.assertEqual(checkpoint(),pin);self.assertEqual(read(),actual);self.assertEqual(stable(overlap.export(db)),stable(ex))
  self.check_rotation_fence(db,cut,checkpoint);self.assertEqual(db.psql('-c','select count(*) from lts_recognition_delta.cuts'),'0');self.assertEqual(db.psql('-c','select withdrawn from lts_recognition_projection.publication where singleton'),'t')
  self.assertEqual(checkpoint(),pin);self.assertEqual(stable(overlap.export(db)),stable(ex));self.assertEqual(self.legacy_audit(db),b);self.assertEqual(rows('e01_replay_receipts'),saved)
  print('E01_REPLAY_PRIVATE_READ_OK '+jr.canonical({'records':54,'unchangedOpeningRecords':51,'reversed':1,'newRoots':2,'movements':59,'totalMinor':actual['totalMinor'],'scopeRows':4,'earned':False,'publicationAuthorized':False}),flush=True)
  return a,b,ex
 def test_all_family_originals_and_protected_legacy_cross_successor(self):
  super().test_all_family_originals_and_protected_legacy_cross_successor()
  require_error(self,lambda:self.read_replay(self.replay_read_db,self.replay_read_cut,self.replay_read_pin,self.replay_read_opening),'E01 read unavailable custody')
  print('E01_REPLAY_PRIVATE_READ_WITHDRAWAL_OK',flush=True)

if __name__=='__main__':unittest.main(testRunner=unittest.TextTestRunner(verbosity=2,resultclass=old.Result))
