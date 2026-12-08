"""Real 036 native staging, after the exact 057 independently audited read.
No native certificate or public release. 056 remains fully enforced.
"""
from copy import deepcopy
import json,subprocess,tempfile,unittest
from pathlib import Path
from unittest.mock import patch
import test_recognition_ownership_read_postgres as private
import test_recognition_unified_postgres as old
import test_recognition_overlap_postgres as overlap
import test_recognition_legacy_bridge_postgres as legacy
import journal_reconcile as jr
import ownership_native_staging as ns
from ownership_read_test_protocol import require_error
W=private.W;R='lts_recognition_records';READER='lts_recognition_snapshot_reader';CUSTODIAN='lts_recognition_snapshot_custodian'

class NativeStagePostgres(private.OwnershipReadPostgres):
 def opening(self):
  # Retain exact independently generated native mathematical comparisons at the
  # moment the inherited fixture creates them. No re-scoring or DB-learned metadata.
  cli=old.cli;captured=[]
  def retain(node,name,*args):
   result=cli(node,name,*args)
   if name=='tests/fixtures/recognition-mathematical-lifecycle.mjs':captured.append(deepcopy(result))
   return result
  with patch.object(old,'cli',side_effect=retain):opening=super().opening()
  self.assertEqual(len(captured),1);self.math_fixture=captured[0]
  return opening
 def audit(self,db,chain,pins,expected,marginal,posted,authorized,label):
  a,b,ex=super().audit(db,chain,pins,expected,marginal,posted,authorized,label)
  if label!='settled':return a,b,ex
  pin=self.read_pin;cut=self.read_cut;checkpoint=lambda:json.loads(legacy.owner_sql(db,f'select {W}.strict_journal_digest()'))['journalDigest']
  self.assertEqual(checkpoint(),pin)
  snapshot=json.loads(legacy.owner_sql(db,f'select {W}.ownership_read_rehearsal({old.quote(cut)},{old.quote(pin)})'))
  witnesses={w['workId']:w['comparisonWire'] for w in self.math_fixture['writes']}
  math_records={r['id']:r for r in self.math_fixture['records']};math_writes={w['workId']:w for w in self.math_fixture['writes']}
  self.assertEqual(set(witnesses),set(math_records))
  for r in snapshot['records']:
   if r['purposeId']=='mathematical:verified-impact':
    w=math_writes[r['workId']];self.assertEqual(w['digest'],r['history'][0]['valuation']['resultDigest']);self.assertEqual(w['comparisonWire'],witnesses[r['workId']]);self.assertEqual(math_records[r['workId']]['targetId'],r['targetId'])
  names=json.loads((old.ROOT/'lib/recognition/expansion/public-category-names.json').read_text());plan=ns.native_records(snapshot,names,witnesses)
  self.assertEqual((len(plan['records']),plan['corrected'],plan['totalMinor']),(52,4,20130))
  for r in plan['records']:
   if r['id'] in math_records:self.assertEqual(r['category'],math_records[r['id']]['category'])
  # The existing indexed native projection is installed only in this distinct
  # disposable scenario. Its public cut fence is still present and active.
  for prefix in ('036','058'):
   paths=list(old.MIG.glob(prefix+'_*.sql'));self.assertEqual(len(paths),1,prefix)
   db.psql('-c',f"set {W}.mode='shadow'",'-f',paths[0],timeout=90)
  q=old.quote;math_wire=ns.encode(witnesses)
  expected_sql=f'select {R}.ownership_stage_document({q(cut)},{q(pin)},{q(math_wire)}::jsonb)'
  doc=json.loads(legacy.owner_sql(db,expected_sql));self.assertEqual(doc,{'records':plan['records'],'audience':json.loads(plan['audience']),'policy':plan['policy'],'earned':False,'publicationAuthorized':False})
  def stage_args(payload=plan['payload'],audience=plan['audience'],policy=plan['policy'],scope=None,math=math_wire,p=pin,c=cut):
   if scope is None:scope=jr.hash_text('local-shadow-publication:'+jr.hash_text(payload)+':'+policy+':'+audience)
   return (c,p,scope,policy,audience,payload,math)
  def stage(*args,**kwargs):
   values=stage_args(*args,**kwargs)
   # Use a private SQL file for the full payload, not a single OS argv entry.
   # Keep all the inherited shadow/legacy session settings and rollback semantics.
   statement=f"select {R}.stage_ownership_rehearsal({','.join(q(x) for x in values)});"
   with tempfile.NamedTemporaryFile(mode='w',suffix='.sql',dir=db.path,delete=False) as f:
    f.write(f"begin; set local {W}.mode='shadow'; set local contribution_points_v1.mode='shadow'; set local contribution_points_v1.intake='on'; set local contribution_points_v1.recognition='on'; set local contribution_points_v1.accounting='on'; set local contribution_points_v1.projection='on';\n{statement}\ncommit;\n");path=Path(f.name)
   try:return db.psql('-f',path,timeout=90)
   finally:path.unlink(missing_ok=True)
  def no_stage():
   self.assertEqual(db.psql('-c',f'select count(*) from {R}.scopes'),'0');self.assertEqual(db.psql('-c',f'select count(*) from {R}.records'),'0');self.assertEqual(db.psql('-c',f'select count(*) from {R}.contributors'),'0');self.assertEqual(checkpoint(),pin)
  # Recompute scope hashes for adversarial payloads; a byte-level manifest hash
  # alone is insufficient. Require the exact full journal reconstruction guard.
  corrected=next(i for i,r in enumerate(plan['records']) if r['status']=='corrected')
  for change in ('omit','duplicate','old owner','forged history','forged amount','forged category','earned'):
   bad=deepcopy(plan['records']);r=bad[corrected]
   if change=='omit':bad.pop(corrected)
   elif change=='duplicate':bad.append(deepcopy(r))
   elif change=='old owner':r['contributors'][0].update(id='github:101',handle='fixture-101')
   elif change=='forged history':r['valuation']['explanation'][0]['detail']='Forged history'
   elif change=='forged amount':r['valuation']['amountMinor']+=1
   elif change=='forged category':r['category']['title']='Forged category'
   else:r['earned']=True
   require_error(self,lambda:stage(payload=ns.encode(bad)),'native ownership stage differs from exact journal projection');no_stage()
  require_error(self,lambda:stage(audience='[]'),'native ownership stage differs from exact journal projection');no_stage()
  require_error(self,lambda:stage(policy='0'*64),'native ownership stage differs from exact journal projection');no_stage()
  require_error(self,lambda:stage(scope='0'*64),'record payload is not bound to the shadow publication scope');no_stage()
  require_error(self,lambda:stage(p='0'*64),'ownership read stale checkpoint');no_stage()
  # Mutate exact mathematical comparison while retaining its route, to exercise
  # digest verification rather than just a JSON/route syntax check.
  bad_witness=deepcopy(witnesses);w=next(iter(bad_witness));bad_witness[w]+=' '
  require_error(self,lambda:stage(math=ns.encode(bad_witness)),'native mathematical comparison differs');no_stage()
  # The raw stage is NOT callable by the normal snapshot custodian in this
  # rehearsal. New exact stage/document helpers are owner-only as well.
  raw_sig=f'{R}.stage(text,text,text,text)';new_sig=f'{R}.stage_ownership_rehearsal(text,text,text,text,text,text,text)';doc_sig=f'{R}.ownership_stage_document(text,text,jsonb)'
  for role in (CUSTODIAN,READER,private.C,private.S,old.ACCOUNTING,old.RUNNER):
   for sig in (raw_sig,new_sig,doc_sig):self.assertEqual(db.psql('-c',f"select has_function_privilege('{role}','{sig}','EXECUTE')"),'f')
  with self.assertRaises(subprocess.CalledProcessError) as err:db.call(CUSTODIAN,R,'stage',(plan['scope'],plan['policy'],'[]','[]'))
  self.assertIn('permission denied',err.exception.stderr);no_stage()
  self.assertEqual(stage(),'t');self.assertEqual(stage(),'f')
  rows=json.loads(db.psql('-c',f"select jsonb_agg(record order by id collate \"C\") from {R}.records where scope={q(plan['scope'])}"));self.assertEqual(rows,plan['records'])
  index=json.loads(db.psql('-c',f"select jsonb_agg(to_jsonb(i)) from {R}.contributors i where scope={q(plan['scope'])}"))
  wanted={(r['id'],p['handle']) for r in rows for p in r['contributors']};self.assertEqual({(i['work'],i['handle']) for i in index},wanted);self.assertEqual(len(index),len(wanted))
  for original in snapshot['records']:
   if original['status']!='corrected':continue
   old_owners={x['beneficiaryId'] for x in original['history'][0]['valuation']['allocations']};current={x['beneficiaryId'] for x in original['current']['allocations']}
   for actor in old_owners-current:self.assertNotIn((original['workId'],ns.handle(actor)),wanted)
   for actor in current:self.assertIn((original['workId'],ns.handle(actor)),wanted)
  scope=json.loads(db.psql('-c',f"select to_jsonb(s) from {R}.scopes s where scope={q(plan['scope'])}"));self.assertEqual(scope,{'scope':plan['scope'],'policy':plan['policy'],'manifest':plan['manifest']})
  self.stage_db=db;self.stage_plan=plan;self.stage_math=math_wire
  self.assert_unavailable(db,plan);self.assertEqual(checkpoint(),pin);self.assertEqual(private.writer.settled.stable(overlap.export(db)),private.writer.settled.stable(ex));self.assertEqual(self.legacy_audit(db),b)
  self.assertEqual(db.psql('-c','select count(*) from lts_recognition_delta.cuts'),'0');self.assertEqual(db.psql('-c','select withdrawn from lts_recognition_projection.publication where singleton'),'t')
  require_error(self,lambda:legacy.owner_sql(db,'insert into lts_recognition_delta.cuts default values'),'ownership correction reader not qualified')
  print('ALL_FAMILY_NATIVE_STAGING_OK '+jr.canonical({'records':len(rows),'corrected':plan['corrected'],'totalMinor':plan['totalMinor'],'indexedCurrentShares':len(index),'manifest':plan['manifest'],'earned':False,'publicationAuthorized':False}),flush=True)
  return a,b,ex
 def assert_unavailable(self,db,plan):
  # Exercise the actual native indexed read path as its original reader role.
  # No public cut exists, so even exact staged records must remain withheld.
  for view,selector,limit in (('list',None,12),('work',plan['records'][0]['id'],1),('target',plan['records'][0]['targetId'],4),('contributor',plan['records'][0]['contributors'][0]['handle'],4)):
   result=json.loads(db.call(READER,R,'read_page',(plan['scope'],1,view,selector,limit,None,None,None,None,None)))
   self.assertEqual(result,{'status':'unavailable'})
 def test_all_family_originals_and_protected_legacy_cross_successor(self):
  super().test_all_family_originals_and_protected_legacy_cross_successor()
  self.assert_unavailable(self.stage_db,self.stage_plan)
  q=old.quote
  require_error(self,lambda:legacy.owner_sql(self.stage_db,f'select {R}.ownership_stage_document({q(self.read_cut)},{q(self.read_pin)},{q(self.stage_math)}::jsonb)'),'ownership read unavailable custody')
  print('ALL_FAMILY_NATIVE_STAGING_WITHDRAWAL_OK',flush=True)

if __name__=='__main__':unittest.main(testRunner=unittest.TextTestRunner(verbosity=2,resultclass=old.Result))
