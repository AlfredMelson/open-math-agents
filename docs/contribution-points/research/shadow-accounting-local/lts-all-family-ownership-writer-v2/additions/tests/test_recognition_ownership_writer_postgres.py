"""Real PostgreSQL 16 rehearsal. Install 056 only in this private scenario.
The inherited original settlement run executes unchanged separately first.
No public snapshot or actual award. Candidate SQL remains unqualified until run.
"""
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from pathlib import Path
from threading import Barrier
import json,subprocess,tempfile,unittest
import test_recognition_all_family_settlement_postgres as settled
import test_recognition_unified_postgres as old
import test_recognition_overlap_postgres as overlap
import test_recognition_legacy_bridge_postgres as legacy
import journal_reconcile as jr
import all_family_correction_preflight as af
import ownership_writer_reconcile as wr

W,C,S=settled.W,settled.C,settled.S

class OwnershipWriterPostgres(settled.AllFamilySettlementPostgres):
 def rotate(self,db,parent,bundle,cov,c,p,role=C):
  # Retain exactly the successful inherited successor request, not any of
  # the deliberately malformed family substitutions. Use the same public
  # custodian API for both the positive replay control and fenced replay.
  result=super().rotate(db,parent,bundle,cov,c,p,role)
  if result=='t':
   self.rotation_request=(parent['digest'],bundle['wire'],bundle['digest'],cov['wire'],cov['digest'],c['wire'],c['digest'],p['wire'],p['digest'])
  return result
 def check_rotation_fence(self,db,active_cut,checkpoint):
  # 051 revokes the old drained rotation API from the custodian. Check that
  # ACL separately from the 056 guard on the supported overlap API.
  before=checkpoint();snapshot=settled.stable(overlap.export(db))
  old_sig=f'{W}.begin_unified_rotation(text)'
  new_sig=f'{W}.activate_overlap_successor(text,text,text,text,text,text,text,text,text)'
  self.assertEqual(db.psql('-c',f"select has_function_privilege('{C}','{old_sig}','EXECUTE')"),'f')
  self.assertEqual(db.psql('-c',f"select has_function_privilege('{C}','{new_sig}','EXECUTE')"),'t')
  with self.assertRaises(subprocess.CalledProcessError) as err:old.call(db,C,'begin_unified_rotation',(active_cut,))
  self.assertIn('permission denied for function begin_unified_rotation',err.exception.stderr)
  # A genuinely accepted request previously returned exact replay ('f').
  # The guard is deliberately before replay and parsing under exclusive
  # custody, so we require the exact guard error, not merely any rejection.
  with self.assertRaises(subprocess.CalledProcessError) as err:old.call(db,C,'activate_overlap_successor',self.rotation_request)
  self.assertIn('ownership correction rotation not qualified',err.exception.stderr)
  self.assertNotIn('permission denied',err.exception.stderr)
  # The fixture already owns the disposable database. Do not grant the
  # custodian access to the obsolete API; test the internal guard as owner.
  with self.assertRaises(subprocess.CalledProcessError) as err:legacy.owner_sql(db,f'select {W}.begin_unified_rotation({old.quote(active_cut)})')
  self.assertIn('ownership correction rotation not qualified',err.exception.stderr)
  self.assertNotIn('permission denied',err.exception.stderr)
  self.assertEqual(checkpoint(),before);self.assertEqual(settled.stable(overlap.export(db)),snapshot)
 def audit(self,db,chain,pins,expected,marginal,posted,authorized,label):
  a,b,ex=super().audit(db,chain,pins,expected,marginal,posted,authorized,label)
  if label!='settled':return a,b,ex
  entries=[e for c in chain for e in overlap.rows(c)];opening=af.opening_items(entries,expected,ex)
  self.assertEqual((len(opening['items']),opening['totalMinor']),(52,20130))
  owners=[f'github:{i}' for i in range(999001,999020) if f'github:{i}' not in opening['balances']][:2];self.assertEqual(len(owners),2)
  requests=[]
  for p in af.FAMILIES:
   rows=sorted((r for r in opening['items'].values() if r['head']['purposeId']==p),key=lambda r:r['head']['workId']);self.assertTrue(rows);requests.append({**rows[0],'beneficiaries':owners})
  def prepare(req):
   with tempfile.TemporaryDirectory(dir=db.path) as d:
    f=Path(d)/'req.json';f.write_text(jr.canonical(req));return old.cli(self.node,'tests/fixtures/recognition-ownership-correction-preflight.mjs',f)
  packets=prepare(requests);ref,rs=wr.expected_postings(opening,requests,packets)
  # The writer candidate is installed ONLY after independently auditing the
  # exact settled journal. No public certificate is present or can be created.
  self.assertEqual(db.psql('-c','select count(*) from lts_recognition_delta.cuts'),'0')
  legacy.owner_sql(db,'select lts_recognition_projection.set_withdrawn(true)')
  db.psql('-c',f"set {W}.mode='shadow'",'-f',old.MIG/'056_recognition_ownership_revisions_shadow.sql',timeout=90)
  checkpoint=lambda:json.loads(legacy.owner_sql(db,f'select {W}.strict_journal_digest()'))['journalDigest']
  reg=lambda r,role=C:old.call(db,role,'register_ownership_revision',(r['wire'],r['digest']))
  def export_rows(table):return json.loads(db.psql('-c',f"select coalesce(jsonb_agg(to_jsonb(x)),'[]'::jsonb) from {W}.{table} x"))
  def stage(r):return json.loads(old.call(db,S,'record_valuation',(r['payload'],r['valuationDigest'],r['previous'])))
  def authorize(r,event=None,expiry=old.EXPIRY,account=None):return json.loads(db.call(old.ACCOUNTING,W,'authorize_shadow',(event or r['event'],r['valuationDigest'],account or r['accountingDigest'],'complete','clear',r['previous'],expiry)))
  first=rs[0];base_checkpoint=checkpoint();self.assertEqual(settled.stable(overlap.export(db)),settled.stable(ex))
  # Positive control after migration installation but before reservations:
  # the exact previously accepted successor remains callable by C, with no
  # mutation. This makes the later denial attributable to correction state.
  self.assertEqual(self.rotation_request[5:7],(chain[-1]['wire'],chain[-1]['digest']))
  self.assertEqual(old.call(db,C,'activate_overlap_successor',self.rotation_request),'f')
  self.assertEqual(checkpoint(),base_checkpoint);self.assertEqual(settled.stable(overlap.export(db)),settled.stable(ex))
  for role in (S,old.ACCOUNTING,old.RUNNER):
   with self.assertRaises(subprocess.CalledProcessError) as err:reg(first,role)
   self.assertIn('permission denied',err.exception.stderr)
  for key in ('amountMinor','reservedUnits','candidateDigest','previousMovementDigest'):
   bad=deepcopy(packets[0]);plan=bad['result']['plan'];plan[key]=plan[key]+1 if key=='amountMinor' else [] if key=='reservedUnits' else '0'*64;bad['result']['planDigest']=jr.digest(plan)
   with self.assertRaises(subprocess.CalledProcessError):reg(old.repack(bad))
   self.assertEqual(checkpoint(),base_checkpoint)
  # Identical registrations may be concurrent. A distinct decision for the
  # same original is not allowed to reserve a second predecessor.
  competing=deepcopy(requests[:1]);competing[0]['beneficiaries']=['github:999090'];other=old.repack(prepare(competing)[0]);barrier=Barrier(2,timeout=30)
  def register_same(_):barrier.wait();return reg(first)
  with ThreadPoolExecutor(max_workers=2) as pool:self.assertEqual(sorted(pool.map(register_same,range(2))),['f','t'])
  self.assertNotEqual(checkpoint(),base_checkpoint)
  with self.assertRaises(subprocess.CalledProcessError):reg(other)
  for r in rs[1:]:self.assertEqual(reg(r),'t')
  self.assertEqual(len(export_rows('ownership_revisions')),4)
  self.check_rotation_fence(db,chain[-1]['digest'],checkpoint)
  for r in rs:
   self.assertEqual(reg(r),'f');self.assertEqual(stage(r)['status'],'valuation_recorded');self.assertEqual(stage(r)['status'],'exact_replay')
   with self.assertRaises(subprocess.CalledProcessError):old.call(db,S,'record_valuation',(r['payload']+' ',r['valuationDigest'],r['previous']))
   with self.assertRaises(subprocess.CalledProcessError):authorize(r,event='fixture:wrong-'+r['valuationDigest'],account='0'*64)
  # Expired and revoked approvals never post. An independent new accounting
  # authorization for the same exact reserved correction can recover it.
  expired='fixture:ownership-expired';revoked='fixture:ownership-revoked'
  self.assertEqual(authorize(first,expired,'2000-01-01T00:00:00Z')['status'],'authorization_recorded');self.assertEqual(self.apply(db,expired)['status'],'authorization_stale')
  self.assertEqual(authorize(first,revoked)['status'],'authorization_recorded');db.call(C,'lts_recognition_shadow_control','revoke_authorization',(revoked,jr.digest('synthetic authorization revocation')))
  try:self.assertNotEqual(self.apply(db,revoked).get('status'),'hypothetical_recorded')
  except subprocess.CalledProcessError as err:self.assertIn('revoked',err.stderr)
  self.assertEqual(len(overlap.export(db)['movements']),52)
  for r in rs:self.assertEqual(authorize(r)['status'],'authorization_recorded');self.assertEqual(authorize(r)['status'],'exact_replay')
  before_rollback=checkpoint();export_before=overlap.export(db)
  rollback=db.psql('-c',f"begin; set local role {old.RUNNER}; set local {W}.mode='shadow'; select {W}.apply_shadow({old.quote(first['event'])}); rollback;")
  self.assertIn('hypothetical_recorded',rollback);self.assertEqual(checkpoint(),before_rollback);self.assertEqual(settled.stable(overlap.export(db)),settled.stable(export_before))
  # Real concurrent postings from each family plus one duplicate retry.
  jobs=rs+[first];barrier=Barrier(len(jobs),timeout=30)
  def apply(r):barrier.wait();return self.apply(db,r['event'])
  with ThreadPoolExecutor(max_workers=len(jobs)) as pool:out=list(pool.map(apply,jobs))
  self.assertEqual(sorted(r['status'] for r in out),['exact_replay']+['hypothetical_recorded']*4);self.assertTrue(all(r['earned'] is False for r in out))
  self.assertNotEqual(checkpoint(),before_rollback);self.assertEqual(self.project(db),4);self.assertEqual(self.project(db),0)
  for r in rs:
   self.assertEqual(self.apply(db,r['event'])['status'],'exact_replay');self.assertEqual(authorize(r)['status'],'exact_replay');self.assertEqual(stage(r)['status'],'exact_replay');self.assertEqual(reg(r),'f')
  with self.assertRaises(subprocess.CalledProcessError):reg(other)
  self.check_rotation_fence(db,chain[-1]['digest'],checkpoint)
  # Deliberately keep both reader mechanisms closed in this rehearsal.
  self.assertEqual(db.psql('-c','select count(*) from lts_recognition_delta.cuts'),'0')
  self.assertEqual(db.psql('-c','select withdrawn from lts_recognition_projection.publication where singleton'),'t')
  with self.assertRaises(subprocess.CalledProcessError):legacy.owner_sql(db,'update lts_recognition_projection.publication set withdrawn=false where singleton')
  with self.assertRaises(subprocess.CalledProcessError) as err:legacy.owner_sql(db,'insert into lts_recognition_delta.cuts default values')
  self.assertIn('ownership correction reader not qualified',err.exception.stderr)
  self.assertEqual({x['authorization_id'] for x in export_rows('ownership_revision_authorizations')},{r['event'] for r in rs}|{expired,revoked})
  after=overlap.export(db);deltas=json.loads(db.psql('-c',f"select coalesce(jsonb_agg(jsonb_build_object('movement_digest',d.movement_digest,'beneficiary_id',d.beneficiary_id,'entitlement_id',d.entitlement_id,'delta_minor',d.delta_minor,'earned',d.earned)),'[]'::jsonb) from {W}.movement_deltas d join {W}.ownership_revisions r on r.valuation_digest=(select m.valuation_digest from {W}.movements m where m.digest=d.movement_digest)"))
  result=wr.audit_posted(ex,after,opening,requests,packets,export_rows('ownership_revisions'),export_rows('ownership_revision_authorizations'),deltas)
  self.assertEqual((result['movements'],result['correctedWorks'],result['totalMinor']),(56,4,20130));self.assertEqual(self.legacy_audit(db),b)
  self.assertFalse(result['earned']);print('ALL_FAMILY_OWNERSHIP_WRITER_OK '+jr.canonical(result),flush=True)
  # The inherited test continues the separate protected legacy projection
  # and global withdrawal. Its 52 count is the original baseline a; closing
  # export includes all 56 immutable movements and is checked on withdrawal.
  return a,b,after

if __name__=='__main__':unittest.main(testRunner=unittest.TextTestRunner(verbosity=2,resultclass=old.Result))
