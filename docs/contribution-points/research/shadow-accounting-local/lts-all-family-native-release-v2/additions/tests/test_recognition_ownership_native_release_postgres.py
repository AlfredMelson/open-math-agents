"""One actual certified native reader on the settled 058 ownership fixture.
No live HTTP site, new browser or production qualification is claimed.
"""
from copy import deepcopy
import json,subprocess,tempfile,unittest
from pathlib import Path
from types import SimpleNamespace
from urllib.parse import urlencode
import test_recognition_ownership_native_staging_postgres as staging
import test_recognition_unified_postgres as old
import test_recognition_overlap_postgres as overlap
import test_recognition_legacy_bridge_postgres as legacy
from ownership_read_test_protocol import require_error
from shadow_publication import READER as READER_LOGIN
from records import RecordReader
import ownership_release_reconcile as rr
import prepare_ownership_release as prepare
import journal_reconcile as jr
W=staging.W;R=staging.R;D='lts_recognition_delta';P='lts_recognition_projection'
C='lts_recognition_snapshot_custodian';B='lts_recognition_snapshot_builder';A='lts_recognition_snapshot_reconciler';U='lts_recognition_snapshot_publisher';READ=staging.READER

class NativeReleasePostgres(staging.NativeStagePostgres):
 def audit(self,db,chain,pins,expected,marginal,posted,authorized,label):
  a,b,ex=super().audit(db,chain,pins,expected,marginal,posted,authorized,label)
  if label!='settled':return a,b,ex
  plan=self.stage_plan;q=old.quote
  # Install only in this freshly staged, still-withdrawn disposable database.
  for prefix in ('047','059'):
   paths=list(old.MIG.glob(prefix+'_*.sql'));self.assertEqual(len(paths),1,prefix)
   db.psql('-c',f"set {W}.mode='shadow'",'-f',paths[0],timeout=90)
  for pd in sorted({r['valuation']['policyDigest'] for r in plan['records'] if r['id'].startswith('expanded:')}):
   self.assertEqual(db.call(old.CUSTODIAN,W,'register_expansion_publication_rates',(pd,)),pd)
  marginal_policies={r['valuation']['policyDigest'] for r in plan['records'] if r['id'].startswith('e01m:')};self.assertEqual(len(marginal_policies),1)
  self.assertEqual(legacy.owner_sql(db,f"select {W}.register_marginal_publication_policy({q(marginal['digest'])})"),next(iter(marginal_policies)))
  scope=plan['scope'];anchor=plan['policy'];authority=rr.sha('disposable-local-custody:'+scope)
  policies=sorted({r['valuation']['policyDigest'] for r in plan['records']})
  epoch=int(db.call(C,D,'advance_epoch',(scope,1,authority)))
  self.assertEqual(db.call(C,D,'pin_publication_policies',(epoch,scope,anchor,json.dumps(policies,separators=(',',':')),authority)),rr.policy_set_digest(anchor,policies))
  self.assertEqual(db.call(A,D,'audit_coverage',(epoch,scope,authority)),'complete')
  checkpoint=lambda:json.loads(legacy.owner_sql(db,f'select {W}.strict_journal_digest()'))['journalDigest']
  pin=checkpoint();through=int(db.psql('-c',f'select revision from {P}.projection_checkpoint where singleton'))
  read_args=(scope,epoch,'list',None,12,None,None,None,None,None)
  def unavailable():self.assertEqual(json.loads(db.call(READ,R,'read_page',read_args)),{'status':'unavailable'})
  unavailable()
  draft=lambda:json.loads(db.call(B,D,'prepare_cut',(epoch,scope,anchor)))
  require_error(self,draft,'ownership correction reader not qualified')
  self.assertEqual(db.psql('-c',f'select count(*) from {D}.cuts'),'0')
  def approval(p=pin,manifest=plan['manifest'],audience=plan['audience']):
   values=(self.read_cut,p,scope,epoch,manifest,audience,self.stage_math,authority)
   return legacy.owner_sql(db,f"select {D}.pin_ownership_release({','.join(q(x) for x in values)})")
  pin_sig=f'{D}.pin_ownership_release(text,text,text,bigint,text,text,text,text)'
  for role in (C,B,A,U,READ,old.CUSTODIAN,old.SCORER,old.ACCOUNTING,old.RUNNER):
   self.assertEqual(db.psql('-c',f"select has_function_privilege('{role}','{pin_sig}','EXECUTE')"),'f')
  require_error(self,lambda:approval(p='0'*64),'ownership read stale checkpoint')
  require_error(self,lambda:approval(manifest='0'*64),'ownership release staged census differs')
  require_error(self,lambda:approval(audience='[]'),'ownership release staged census differs')
  self.assertEqual(db.psql('-c',f'select count(*) from {D}.ownership_release_pin'),'0')
  self.assertEqual(approval(),'t');self.assertEqual(checkpoint(),pin);unavailable()
  response=draft();self.assertEqual(response['status'],'prepared');self.assertIs(response['earned'],False);cut=response['cut'];generation=cut['generation']
  require_error(self,draft,'ownership correction reader not qualified')
  self.assertEqual(db.psql('-c',f'select count(*) from {D}.cuts'),'1');unavailable()
  source,activity=map(json.loads,db.command(A,f"select coalesce(jsonb_agg(r order by (r->>'sequence')::bigint),'[]'::jsonb) from {D}.reconciliation_source({generation}) r; select coalesce(jsonb_agg(to_jsonb(a)),'[]'::jsonb) from {D}.reconciliation_activity({generation}) a").splitlines())
  receipt=rr.verify_cut(cut,source,activity,ex,plan,epoch,through)
  self.assertEqual((receipt['movements'],receipt['totalMinor'],receipt['earned']),(56,20130,False))
  approved=json.loads(db.psql('-c',f'select to_jsonb(p) from {D}.ownership_release_pin p where singleton'))
  self.assertEqual((approved['member_digest'],approved['activity_digest']),(receipt['memberDigest'],receipt['activityDigest']))
  def certify(digest=receipt['activityDigest'],count=cut['member_count']):return db.call(A,D,'certify_cut',(generation,count,cut['member_digest'],scope,anchor,digest,receipt['receipt']))
  def publish(evidence=receipt['receipt'],auth=authority):
   return db.command(U,f"select {D}.publish_cut({generation},{q(evidence)},{q(auth)},statement_timestamp()+interval '240 seconds')")
  self.assertEqual(publish(),'f');self.assertEqual(certify(count=cut['member_count']-1),'f')
  require_error(self,lambda:certify('0'*64),'ownership receipt does not match exact approved activity')
  self.assertEqual(db.psql('-c',f'select count(*) from {D}.receipts'),'0');unavailable()
  self.assertEqual(certify(),'t');unavailable();self.assertEqual(publish(evidence='0'*64),'f')
  require_error(self,lambda:publish(auth='0'*64),'ownership publication state differs from approved cut')
  self.assertEqual(db.psql('-c',f'select count(*) from {D}.activity'),'0');self.assertEqual(db.psql('-c',f'select count(*) from {D}.totals'),'0');unavailable()
  self.assertEqual(publish(),'t');self.assertEqual(checkpoint(),pin)
  self.assertEqual(db.psql('-c',f'select withdrawn from {P}.publication where singleton'),'t')
  self.assertEqual(db.psql('-c',f'select count(*) from {D}.receipts'),'1')
  self.assertEqual(db.psql('-c',f'select count(*) from {D}.cuts'),'1')
  # The established Python native gateway is reused without re-staging. All
  # actual reads use the original read-only login and standard 500ms DB bound.
  floor=db.path/'minimum-publication-epoch';floor.write_text(str(epoch)+'\n')
  reader=RecordReader.__new__(RecordReader);reader.publication=SimpleNamespace(db=db,scope=scope,floor=floor);reader.reader_user=READER_LOGIN;reader.token=b'a'*64
  observations=[]
  def read(**params):
   query=urlencode(params);code,payload=reader.read('/recognition/v1/records?'+query);self.assertEqual(code,200,(query,payload));self.assertEqual(payload['schema'],'lts.recognition.public.v4');self.assertEqual((payload['cut']['epoch'],payload['cut']['generation'],payload['cut']['digest']),(epoch,generation,scope));self.assertTrue(all(r['earned'] is False for r in payload['records']));observations.append({'query':query,'payload':payload});return payload
  def walk(**params):
   rows=[];cursor=None;seen=set()
   while True:
    page=read(**params,**({'cursor':cursor} if cursor else {}));rows.extend(page['records']);cursor=page['nextCursor']
    if not cursor:return rows
    self.assertNotIn(cursor,seen);seen.add(cursor);self.assertLess(len(seen),65)
  records=plan['records'];self.assertEqual(walk(view='list',limit=12),records)
  corrected=[r for r in records if r['status']=='corrected'];self.assertEqual(walk(view='list',status='corrected',limit=12),corrected)
  for r in corrected:self.assertEqual(read(view='work',id=r['id'],limit=1)['records'],[r])
  for target in sorted({r['targetId'] for r in corrected}):
   self.assertEqual(walk(view='target',id=target,limit=4),[r for r in records if r['targetId']==target])
  # Both former and current beneficiaries are queried; unrelated valid credit
  # stays indexed. Historical identifiers must not leak into current indexing.
  actors=json.loads(plan['audience'])
  for actor in actors:
   handle=staging.ns.handle(actor);wanted=[r for r in records if any(p['handle']==handle for p in r['contributors'])]
   self.assertEqual(walk(view='contributor',id=handle,limit=4),wanted)
  stale_args=(scope,epoch,'list',None,12,None,None,epoch,generation+1,records[0]['id'])
  self.assertEqual(json.loads(db.call(READ,R,'read_page',stale_args)),{'status':'stale_cursor'})
  published=json.loads(db.call(READ,D,'leaderboard',(scope,epoch,None,None,None,None,100)))
  self.assertEqual(published['status'],'available');self.assertEqual({r['beneficiary_id']:r['amount_minor'] for r in published['items'] if r['amount_minor']},receipt['balances'])
  # Model validation is against the actual scratch read-model after its exact
  # anchor change. All inherited live tests ran BEFORE this change.
  model=old.ROOT/'lib/recognition/read-model.ts';marginal_model=old.ROOT/'lib/recognition/expansion/marginal-public-read.ts';originals={p:p.read_bytes() for p in (model,marginal_model)}
  try:
   prepare.prepare(old.ROOT)
   with tempfile.NamedTemporaryFile(mode='w',suffix='.json',dir=db.path,delete=False) as f:
    json.dump(observations,f,separators=(',',':'));fp=Path(f.name)
   try:model_check=old.cli(self.node,'tests/fixtures/recognition-ownership-release-model.mjs',fp)
   finally:fp.unlink(missing_ok=True)
   self.assertEqual(model_check['queries'],len(observations));self.assertFalse(model_check['earned']);self.assertGreaterEqual(model_check['records'],52)
  finally:
   for path,content in originals.items():path.write_bytes(content)
  # Simulate derived-state corruption using owner-only transactions, and read
  # through the ordinary reader role in the same transaction. Always roll back.
  args=','.join(q(v) for v in read_args)
  first=records[0]['id'];row=f'scope={q(scope)} and id={q(first)}';one=f'(movement_sequence,beneficiary_id)=(select movement_sequence,beneficiary_id from {P}.beneficiary_activity order by movement_sequence,beneficiary_id limit 1)'
  delta_one=f'(epoch,movement_sequence,beneficiary_id)=(select epoch,movement_sequence,beneficiary_id from {D}.activity order by epoch,movement_sequence,beneficiary_id limit 1)'
  mutations=(f"update {R}.records set record=jsonb_set(record,'{{summary}}','\"forged\"') where {row}",
   f"delete from {R}.contributors where (scope,handle,work)=(select scope,handle,work from {R}.contributors order by work,handle limit 1)",
   f"update {P}.beneficiary_activity set delta_minor=delta_minor+1 where {one}",
   f"update {D}.activity set delta_minor=delta_minor+1 where {delta_one}",
   f"update {D}.totals set amount_minor=amount_minor+1 where (epoch,beneficiary_id)=(select epoch,beneficiary_id from {D}.totals order by epoch,beneficiary_id limit 1)")
  for mutation in mutations:
   result=db.psql('-c',f"begin; set local {W}.mode='shadow'; {mutation}; set local role {READ}; select {R}.read_page({args}); rollback;",timeout=90)
   self.assertEqual(json.loads(result),{'status':'unavailable'},mutation)
   self.assertEqual(checkpoint(),pin)
   self.assertEqual(reader.read('/recognition/v1/records?view=work&limit=1&id='+corrected[0]['id'])[0],200)
  self.assertEqual(staging.private.writer.settled.stable(overlap.export(db)),staging.private.writer.settled.stable(ex));self.assertEqual(self.legacy_audit(db),b)
  self.check_rotation_fence(db,self.read_cut,checkpoint)
  self.release_reader=reader;self.release_epoch=epoch;self.release_scope=scope;self.release_work=corrected[0]['id']
  print('ALL_FAMILY_NATIVE_CERTIFIED_READ_OK '+jr.canonical({'records':len(records),'corrected':len(corrected),'movements':receipt['movements'],'totalMinor':receipt['totalMinor'],'nativeModelQueries':model_check['queries'],'earned':False,'productionAuthorized':False}),flush=True)
  return a,b,ex
 def test_all_family_originals_and_protected_legacy_cross_successor(self):
  super().test_all_family_originals_and_protected_legacy_cross_successor()
  self.assertEqual(self.release_reader.read('/recognition/v1/records?view=work&limit=1&id='+self.release_work)[0],503)
  out=json.loads(self.stage_db.call(READ,D,'leaderboard',(self.release_scope,self.release_epoch,None,None,None,None,100)))
  self.assertEqual(out['status'],'unavailable')
  print('ALL_FAMILY_NATIVE_CERTIFIED_WITHDRAWAL_OK',flush=True)

if __name__=='__main__':unittest.main(testRunner=unittest.TextTestRunner(verbosity=2,resultclass=old.Result))
