import test from 'node:test';
import assert from 'node:assert/strict';
import {mkdtempSync,readFileSync,writeFileSync,mkdirSync,rmSync,existsSync,readdirSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fixture,pair} from './shield-fixture.mjs';
import {Store,ZERO} from '../tools/shield/store.mjs';
import {seal,hash,verifyReceipt,digest,signed,verifyCatalog,encode,BUNDLE,checkOpening,open} from '../tools/shield/protocol.mjs';
import {proposal,recordWitness,attest,checkStamp,checkStore,inclusion,policyId} from '../tools/shield/witness.mjs';
import {archive,restore,checkRotation} from '../tools/shield/recovery.mjs';
import {health} from '../tools/shield/operations.mjs';
import {handle} from '../tools/shield/service.mjs';

const content='theorem protectedCanary : True := trivial';
const proof=(text=content)=>({path:'proofs/mo-1.lean',content:text});
function setup(t) {
  const x=fixture(),w=pair(),dir=mkdtempSync(join(tmpdir(),'shield-custody-'));
  const config={...x.config,database:join(dir,'private.db')};
  const s=new Store(config.database,config,true);
  t.after(()=>{s.db.close();rmSync(dir,{recursive:true,force:true});});
  const directory=join(dir,'witness');
  mkdirSync(directory,{mode:0o700});
  const a={directory,witness:w.public,root:x.root,privateKey:w.private,last:ZERO};
  const admit=(account='1')=>s.admit(seal(config.catalog,account,x.target,[proof()])).receipt;
  return {...x,s,dir,config,w,a,admit};
}
test('witness verifies continuity, inclusion and independent high-water marks without contributor metadata',t=>{
  const {s,w,a,admit,catalog,root}=setup(t);
  const r=admit(), first=proposal(s,null,w.public);
  const {stamp,last}=recordWitness(a.directory,first,a);
  verifyReceipt(r,catalog,root);
  inclusion(r,first.entries,stamp,root,w.public);
  assert.throws(()=>inclusion({...r,account:'2'},first.entries,stamp,root,w.public));
  for (const v of [content,r.id,r.account+'-secret',r.commitment,r.receiptId,'proofs/'])
    assert.ok(!encode(first).includes(v) && !encode(stamp).includes(v));
  assert.throws(()=>recordWitness(a.directory,first,a));
  assert.throws(()=>checkStamp({...stamp,at:stamp.at-1},root,w.public));
  assert.throws(()=>checkStamp(stamp,root,pair().public));
  a.last=last;
  const second=admit('2'); admit('3');
  const more=proposal(s,stamp,w.public);
  for(const entries of [[],more.entries.slice(1),[...more.entries].reverse(),
    [{...more.entries[0],leaf:ZERO},more.entries[1]]])
    assert.throws(()=>attest({...more,entries},stamp,root,w.public,w.private));
  assert.throws(()=>attest(more,stamp,root,w.public,w.private,stamp.at+1_000_000));
  assert.throws(()=>attest(more,null,root,w.public,w.private));
  const next=recordWitness(a.directory,more,a);
  assert.equal(next.stamp.floor.seq,3);
  inclusion(second,more.entries,next.stamp,root,w.public,stamp);
  assert.throws(()=>inclusion(second,more.entries,next.stamp,root,w.public,next.stamp));
  const {signature,...old}=stamp;
  const late=signed('witness',{...old,at:second.received+1},w.private);
  assert.throws(()=>proposal(s,late,w.public));
  assert.throws(()=>attest(more,stamp,root,w.public,w.private,more.record.checkpoint.at+300001));
  assert.throws(()=>recordWitness(a.directory,more,a));
  const journal=readdirSync(a.directory).sort();
  rmSync(join(a.directory,journal[1]));
  assert.throws(()=>recordWitness(a.directory,more,{...a,last:next.last}));
  // A fork at the original length cannot advance the honest journal.
  const rival=new Store(':memory:',s.config);
  rival.admit(seal(catalog,'4',r.target,[proof()]));
  assert.throws(()=>proposal(rival,stamp,w.public));
  rival.db.close();
});

test('custodians must jointly restore the witnessed exact history, suspended, without restoring stale withdrawals',async t=>{
  const {s,dir,w,a,admit,config}=setup(t);
  const r=admit();
  const data=pair('rsa'),escrow=pair('rsa');
  const keys={data:data.private,escrow:escrow.private};
  const pubs={data:data.public,escrow:escrow.public};
  const {stamp,last}=recordWitness(a.directory,proposal(s,null,w.public),a);
  const packet=join(dir,'backup');
  await assert.rejects(archive(s,packet,{data:data.public,escrow:data.public},stamp,w.public));
  await archive(s,packet,pubs,stamp,w.public);
  await assert.rejects(archive(s,packet,pubs,stamp,w.public));
  assert.deepEqual(readdirSync(packet).sort(),['data','escrow','manifest.json']);
  for(const name of readdirSync(packet)) {
    const bytes=readFileSync(join(packet,name));
    for(const secret of [content,'PRIVATE KEY',r.id,config.indexKey])
      assert.ok(!bytes.includes(secret));
  }
  const {signing,indexKey,decrypt,...policy}=config;
  const recovered=join(dir,'recovered');
  await assert.rejects(restore(packet,recovered,policy,{...keys,data:keys.escrow},stamp,w.public));
  await assert.rejects(restore(packet,recovered,{...policy,revoked:[r.key]},keys,stamp,w.public));
  assert.ok(!existsSync(recovered));
  const key=config.decrypt[r.key];delete config.decrypt[r.key];
  assert.throws(()=>s.read(r.id));
  assert.ok(health(s,true).errors>0);
  await restore(packet,recovered,policy,keys,stamp,w.public);
  const state=JSON.parse(readFileSync(join(recovered,'sealed-state.json')));
  const db=new Store(join(recovered,'store.db'),{...policy,...state});
  assert.equal(db.read(r.id).files[0].content,content);
  assert.equal(db.status('1',r.id).receipt.seq,1);
  assert.throws(()=>db.catalog());
  assert.equal(state.publishing,false);
  db.db.close();
  config.decrypt[r.key]=key;
  s.withdraw('1',r.id);
  const updated=recordWitness(a.directory,proposal(s,stamp,w.public),{...a,last}).stamp;
  assert.equal(updated.floor.seq,stamp.floor.seq);
  assert.throws(()=>checkStore(s,stamp,w.public,true));
  await assert.rejects(restore(packet,join(dir,'stale'),policy,keys,updated,w.public));
  const latest=join(dir,'latest');
  await archive(s,latest,pubs,updated,w.public);
  await restore(latest,join(dir,'current'),policy,keys,updated,w.public);
  const restored=new Store(join(dir,'current/store.db'),{...config,floor:updated.floor,enabled:false,publishing:false});
  assert.equal(restored.status('1',r.id).state,'withdrawn');
  restored.db.close();
  const corrupt=join(latest,'data'),b=readFileSync(corrupt);b[0]^=1;writeFileSync(corrupt,b);
  await assert.rejects(restore(latest,join(dir,'corrupt'),policy,keys,updated,w.public));
  assert.ok(!existsSync(join(dir,'corrupt')));
  assert.ok(!readdirSync(dir).some(f=>f.startsWith('.shield-')));
});

test('rotation checks surviving ciphertext, trust roles and interrupted handover, stale witness suspends intake',async t=>{
  const {s,admit,w,a,config,authority}=setup(t);
  const r=admit(), stamp=recordWitness(a.directory,proposal(s,null,w.public),a).stamp;
  const {signature,...old}=config.catalog, signer=pair(), wrap=pair('rsa');
  const next={...config,catalog:signed('catalog',{...old,from:old.from+1,until:old.until+1,
    signing:signer.public,encryption:wrap.public},authority.private),signing:signer.private,
    decrypt:{...config.decrypt,[digest(wrap.public)]:wrap.private}};
  assert.throws(()=>checkRotation(s,{...next,decrypt:{[digest(wrap.public)]:wrap.private}},stamp,w.public));
  assert.throws(()=>checkRotation(s,{...next,signing:config.signing},stamp,w.public));
  assert.throws(()=>checkRotation(s,{...next,revoked:[r.key]},stamp,w.public));
  assert.equal(checkRotation(s,next,stamp,w.public).length,64);
  assert.equal(stamp.policy,policyId(s.config));
  assert.equal(s.read(r.id).files[0].content,content);
  const after=new Store(config.database,{...next,floor:stamp.floor});
  assert.equal(after.read(r.id).receipt.seq,r.seq);
  after.config.witnessUntil=Date.now()-1;
  assert.equal((await handle(new Request('https://test.invalid/api/shield'),after)).status,503);
  assert.throws(()=>after.catalog());
  after.db.close();
});

test('signed bundle capability, canonical dependency graph, version separation and explicit review',async t=>{
  const {s,config,catalog,target,authority}=setup(t);
  const {signature,...prior}=catalog;
  const c=signed('catalog',{...prior,bundles:BUNDLE},authority.private);
  const root=proof('import ShieldSupport.Base\n'+content);
  const support={path:'ShieldSupport/Base.lean',content:'import Mathlib\ntheorem base : True := trivial'};
  const files=[root,support];
  assert.throws(()=>seal(catalog,'1',target,files));
  assert.throws(()=>verifyCatalog({...catalog,bundles:BUNDLE},config.root));
  for(const bad of [
    [root,{...support,path:'../Base.lean'}],[root,{...support,path:'ShieldSupport/Missing.lean'}],
    [root,{...support,content:'import ShieldSupport.Base\n'+content}],
    [root,support,{...support,path:'ShieldSupport/Unused.lean'}],
    [root,{...support,content:'import Unpinned\n'+content}],
    [root,{...support,content:content+'\nimport Mathlib'}],
    [root,support,support],
  ]) assert.throws(()=>seal(c,'1',target,bad),/invalid Shield record/);
  const e=seal(c,'1',target,files);
  const context={version:catalog.version,policy:e.policy,account:e.account,target,id:e.id,catalog:e.catalog,key:e.key};
  const manifest=files.map(({path,content},i)=>({path,bytes:Buffer.byteLength(content),sha256:digest(content),
    imports:[i===0?'ShieldSupport.Base':'Mathlib']}));
  const forged=hash('content',{...context,manifest,opening:ZERO});
  assert.throws(()=>checkOpening({...context,commitment:forged},files,ZERO));
  const result=open(e,c,config.decrypt[e.key]);
  assert.throws(()=>open({...e,version:catalog.version},c,config.decrypt[e.key]));
  assert.throws(()=>checkOpening(e,[root,{...support,content:support.content+' '}],result.opening));
  config.catalog=c;
  const row=s.admit(e);
  assert.equal(row.state,'review');
  assert.equal(s.claim(),null);
  assert.throws(()=>s.approval(e.id));
  assert.equal(s.admit(e).receipt.seq,row.receipt.seq);
  assert.equal(s.activity(target.problem).pending,1);
});

test('clock rollback after an empty checkpoint and expired in-flight evidence cannot advance a decision',async t=>{
  const {s,config,w,a,admit}=setup(t);
  const current=recordWitness(a.directory,proposal(s,null,w.public),a);
  config.stamp={...current.stamp,at:Date.now()+60_000};
  assert.throws(()=>admit());
  assert.equal(s.head().seq,0);
  config.stamp=current.stamp;
  const r=admit();
  config.requireValidation=true;
  config.witnessUntil=Date.now()+60_000;
  await s.work(()=>{
    config.witnessUntil=Date.now()-1;
    return {result:'verified',validation:hash('fixture',r)};
  },{image:config.images[0]});
  assert.equal(s.status('1',r.id).state,'review');
  assert.throws(()=>s.approval(r.id));
  assert.throws(()=>s.expire(30));
});
