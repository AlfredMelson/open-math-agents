import {test} from 'node:test';
import assert from 'node:assert/strict';
import {mkdtempSync, rmSync, readFileSync} from 'node:fs';
import {join} from 'node:path';
import {tmpdir} from 'node:os';
import {execFileSync} from 'node:child_process';
import {fixture, pair} from './shield-fixture.mjs';
import {forward, reserved, partitionLedger, publicCounts, scopes} from '../lib/shield.ts';
import {parseKeys} from '../lib/submitcore.ts';
import {Store, DAY, ZERO, scopeOf} from '../tools/shield/store.mjs';
import {reconcile} from '../tools/shield/priority.mjs';
import {gateway} from '../tools/shield/host.mjs';
import {handle,github} from '../tools/shield/service.mjs';
import {health} from '../tools/shield/operations.mjs';
import * as p from '../tools/shield/protocol.mjs';

const synthetic='-- PRIVATE-CANARY-' + p.random() + '\n';
const files=(content=synthetic,path='proofs/mo-1.lean')=>[{path,content}];
const url='https://lefttosolve.com/api/shield';
function setup(t, disk=false) {
  const f=fixture(), {config,catalog,target}=f;
  const dir=mkdtempSync(join(tmpdir(),'shield-test-'));
  const path=disk ? join(dir,'test.sqlite') : ':memory:';
  const s=new Store(path,config,disk);
  t.after(()=>{if(s.db.isOpen) s.db.close();rmSync(dir,{recursive:true,force:true});});
  const envelope=(account='1',text=synthetic)=>p.seal(catalog,account,target,files(text));
  return {...f,s,dir,path,envelope,image:config.images[0]};
}
function authorize(f,id,collaborators=[]) {
  const data=f.s.approval(id,collaborators);
  const comparison=p.signed('comparison',{id,leaf:data.leaf,verification:data.verification,proof:p.random()},f.review.private);
  return p.signed('release',{...data,comparison},f.release.private);
}
function rotate(f,key=f.catalog.encryption) {
  const {signature,...old}=f.catalog;
  const signing=pair();
  f.config.catalog=p.signed('catalog',{...old,signing:signing.public,encryption:key},f.authority.private);
  f.config.signing=signing.private;
}

test('complete immutable bytes, randomized commitments and domain separation',t=>{
  const {catalog,root,config,target,s}=setup(t);
  const opening=p.random(), work=files(synthetic+'λ\r\n'), e=p.seal(catalog,'1',target,work,opening);
  const e2=p.seal(catalog,'1',target,work);
  assert.notEqual(e.commitment,e2.commitment);
  assert.notEqual(e.ciphertext,e2.ciphertext);
  const {receipt:r}=s.admit(e);
  assert.deepEqual(p.open(e,catalog,config.decrypt[e.key]),{files:work,opening});
  p.checkOpening(r,work,opening);
  assert.throws(()=>p.checkOpening(r,files(work[0].content.replace('λ','α')),opening));
  assert.throws(()=>p.checkOpening(r,files(synthetic+'λ\n'),opening));
  assert.throws(()=>p.checkOpening(r,work,p.random()));
  assert.throws(()=>p.verifyReceipt(r,catalog,root,e2));
  assert.throws(()=>p.verifyCatalog(catalog,pair().public));
  assert.throws(()=>p.verifyCatalog(catalog,root,catalog.until));
  assert.throws(()=>p.verifyCatalog(catalog,root,catalog.from-1));
  assert.throws(()=>p.authentic('comparison',r,catalog.signing));
  for(const key of Object.keys(r)) {
    const changed={...r,[key]:typeof r[key]==='number'? r[key]+1 : p.random()};
    assert.throws(()=>p.verifyReceipt(changed,catalog,root,e),key);
  }
  assert.throws(()=>s.admit(e2),err=>err.body.id===e.id);
  assert.equal(s.head().seq,1);
});

test('reject each changed envelope field, inconsistent packages, downgrade and truncation before acceptance',t=>{
  const {s,catalog,target,envelope,config}=setup(t);
  const e=envelope();
  for(const key in e) {
    const changed={...e,[key]:key==='target'?catalog.targets[1]:key==='account'?'2':p.random()};
    assert.throws(()=>s.admit(changed),key);
  }
  for(const edit of [{time:0},{ciphertext:e.ciphertext.slice(0,-2)},{version:0},{target:{...target,statement:p.random()}},
    {tag:e.tag+'='},{key:'../../key'},{ciphertext:[]},{commitment:''},{account:'0'}]) assert.throws(()=>s.admit({...e,...edit}));
  for(const content of ['', ' \t', '\0', '\ud800','a'.repeat(1_900_001)]) assert.throws(()=>p.seal(catalog,'1',target,files(content)));
  for(const path of ['proofs/../x.lean','a','proofs/mo-2.lean','proofs/mo-1.txt','reductions/mo-1.R000.lean'])
    assert.throws(()=>p.seal(catalog,'1',target,files('x',path)));
  for(const list of [[],[...files(),...files()], [{...files()[0],extra:'bad'}]])
    assert.throws(()=>p.seal(catalog,'1',target,list));
  const real=config.decrypt[e.key];
  config.decrypt[e.key]=pair('rsa').private;
  assert.throws(()=>s.admit(e));
  config.decrypt[e.key]=real;
  config.revoked.push(e.key);
  assert.throws(()=>s.admit(e));
  assert.equal(s.head().seq,0);
});

test('all receipt writes are atomic, replayable and externally checkpointed',t=>{
  const {s,envelope,config,path,catalog,root}=setup(t,true), e=envelope();
  for(const table of ['catalogs','receipts','requests','objects','jobs','events']) {
    s.db.exec("CREATE TRIGGER stop BEFORE INSERT ON "+table+" BEGIN SELECT RAISE(ABORT,'interruption'); END");
    assert.throws(()=>s.admit(e,p.random()));
    assert.equal(s.head().seq,0);
    s.db.exec('DROP TRIGGER stop');
  }
  const first=s.admit(e,p.random());
  assert.equal(s.admit(e).receipt.receiptId,first.receipt.receiptId);
  for(const sql of ['UPDATE receipts SET seq=9','DELETE FROM objects','DELETE FROM receipts',
    "UPDATE jobs SET state='published'",'INSERT OR REPLACE INTO receipts SELECT * FROM receipts',
    'UPDATE events SET at=0']) assert.throws(()=>s.db.exec(sql));
  const {entries,checkpoint}=s.log(0);
  const floor=p.verifyLog(entries,checkpoint,catalog,root,undefined,first.receipt);
  assert.throws(()=>p.verifyLog([],checkpoint,catalog,root));
  assert.throws(()=>p.verifyLog([{...entries[0],leaf:p.random()}],checkpoint,catalog,root));
  s.db.close();
  assert.throws(()=>new Store(path,{...config,floor:{seq:1,chain:ZERO}}));
  assert.throws(()=>new Store(path,{...config,indexKey:p.random()}));
  assert.throws(()=>new Store(path+'.missing',config));
  const reopened=new Store(path,{...config,floor});
  assert.deepEqual(reopened.admit(e),first);
  assert.equal(health(reopened,true).errors,0);
  reopened.db.exec("DROP TRIGGER fixed_objects_UPDATE; UPDATE objects SET envelope=json_set(envelope,'$.tag','x')");
  assert.equal(health(reopened,true).errors,1);
  assert.throws(()=>reopened.read(e.id));
  reopened.db.close();
});

test('cryptographic continuity through rotation, revocation and suspension',t=>{
  const f=setup(t), {s,config,envelope,root,catalog,target}=f;
  const a=envelope(), old=s.admit(a), key=pair('rsa');
  rotate(f,key.public);
  config.decrypt[p.digest(key.public)]=key.private;
  assert.deepEqual(s.admit(a),old);
  assert.throws(()=>s.admit(envelope('2')));
  const b=p.seal(config.catalog,'2',target,files());
  s.admit(b);
  p.verifyReceipt(old.receipt,catalog,root);
  assert.equal(s.read(a.id).receipt.seq,1);
  assert.equal(s.read(b.id).receipt.seq,2);
  config.revoked.push(a.key);
  assert.throws(()=>s.read(a.id));
  assert.deepEqual(s.admit(a),old);
  config.enabled=false;
  assert.throws(()=>s.claim());
  assert.equal(s.history('2').history.length,1);
  assert.throws(()=>s.status('2',a.id));
});

test('out-of-order verification and scoped priority with exact retries, changed work and distinct value',t=>{
  const f=setup(t), {s,image,config,catalog,target,envelope}=f;
  const a=envelope(), b=envelope('2'), c=envelope('1','changed');
  for(const e of [a,b,c]) s.admit(e);
  const r=p.seal(catalog,'3',target,files('reduction','reductions/mo-1.R1.lean'));
  s.admit(r);
  const first=s.claim(), second=s.claim(), correction=s.claim(), reduction=s.claim();
  assert.equal(s.finish(second,'verified',image),true);
  assert.equal(s.finish(second,'verified',image),false);
  assert.equal(s.finish(reduction,'verified',image),true);
  assert.equal(s.priority(r.id).candidate,r.id);
  assert.ok(s.priority(b.id).holds.includes('earlier_pending'));
  assert.equal(s.finish(first,'verified',image),true);
  s.finish(correction,'verified',image);
  assert.equal(s.priority(b.id).candidate,a.id);
  assert.deepEqual(s.priority(b.id).eligible,[a.id,b.id,c.id]);
  assert.equal(s.admit(a).receipt.seq,1);
  assert.equal(s.admit(c).receipt.seq,3);
  assert.equal(s.history('1',3).history[0].receipt.id,a.id);
  assert.ok(s.priority(b.id).provisional);
  assert.equal(config.publishing,true);
});

test('leases, withdrawal, stalled reviews and repeat decision replay',async t=>{
  const f=setup(t),{s,image,review,envelope,config}=f;
  const a=envelope(),b=envelope('2');
  s.admit(a);s.admit(b);
  await assert.rejects(s.work(()=>assert.fail(),{image:'unknown'}));
  const first=s.claim();
  s.withdraw('1',a.id);
  assert.equal(s.finish(first,'verified',image),false);
  assert.throws(()=>s.withdraw('1',b.id));
  const worker=s.claim();
  t.mock.timers.enable({apis:['Date'],now:Date.now()});
  t.mock.timers.tick(3600001);
  const again=s.claim();
  assert.equal(again.id,worker.id);
  assert.equal(s.finish(worker,'invalid',image),false);
  s.finish(again,'retry',image);
  t.mock.timers.tick(60001);
  const final=s.claim();
  s.finish(final,'retry',image);
  assert.equal(s.status('2',b.id).state,'review');
  function decision(action) {
    const {serial,leaf}=s.get('SELECT MAX(serial) AS serial,leaf FROM receipts JOIN events USING(id) WHERE id=?',b.id);
    return p.signed('review',{id:b.id,serial,leaf,action},review.private);
  }
  const retry=decision('retry'), stale=decision('invalid');
  s.decision(b.id,retry);
  await s.work(()=>{config.images=[];return 'verified';},{image});
  assert.throws(()=>s.decision(b.id,retry));
  assert.throws(()=>s.decision(b.id,stale));
  s.decision(b.id,decision('invalid'));
  assert.equal(s.status('2',b.id).state,'invalid');
  t.mock.timers.tick(31*DAY);
  assert.equal(s.expire(30),2);
  assert.equal(s.expire(30),0);
  assert.equal(health(s,true).errors,0);
  assert.equal(s.history('2').history.length,1);
});

test('publication needs a bound verdict, distinct comparison, authorized attribution and current pins',async t=>{
  const f=setup(t), {s,config,image,envelope,catalog}=f, e=envelope();
  s.admit(e);
  assert.throws(()=>s.approval(e.id));
  assert.equal((await handle(new Request(url+'?published='+e.id),s)).status,404);
  await s.work(async job=>{assert.deepEqual(job.files,files());return 'verified';},{image});
  const auth=authorize(f,e.id,['7']);
  for(const change of [{account:'2'},{collaborators:[]},{comparison:null},{verification:p.random()}])
    assert.throws(()=>s.publish({...auth,...change}));
  const release=config.release;
  config.release=config.review.trim();
  assert.throws(()=>s.publish(p.signed('release',{...auth,signature:undefined},f.review.private)));
  config.release=release;
  assert.throws(()=>new Store(':memory:',{...config,review:config.catalog.signing.trim()}));
  config.publishing=false;
  assert.throws(()=>s.publish(auth));
  config.publishing=true;
  const {signature,...body}=catalog;
  config.catalog=p.signed('catalog',{...body,targets:[catalog.targets[1]]},f.authority.private);
  assert.throws(()=>s.publish(auth));
  config.catalog=catalog;
  s.db.exec("CREATE TRIGGER stop BEFORE UPDATE ON jobs BEGIN SELECT RAISE(ABORT,'interruption'); END");
  assert.throws(()=>s.publish(auth));
  assert.throws(()=>s.publication(e.id));
  s.db.exec("DROP TRIGGER stop");
  assert.equal(s.publish(auth),true);
  assert.equal(s.publish(auth),false);
  assert.throws(()=>s.withdraw('1',e.id));
  assert.equal(s.get('SELECT COUNT(*) AS n FROM releases').n,1);
  const published=await (await handle(new Request(url+'?published='+e.id),s)).json();
  assert.deepEqual(published.files,files());
  assert.equal(published.receipt.account,'1');
  assert.deepEqual(published.authorization.collaborators,['7']);
  p.checkOpening(published.receipt,published.files,published.opening);
  config.archives=[{review:config.review,release:config.release,images:config.images}];
  config.images=[];
  assert.deepEqual(s.publication(e.id).files,files());
  config.review=pair().public;
  assert.deepEqual(s.publication(e.id).files,files());
  config.revoked.push(p.digest(config.archives[0].review));
  assert.throws(()=>s.publication(e.id));
});

test('signed sessions, owner-only actions, projected public metadata and placeholder canaries',async t=>{
  const {s,catalog,dir,envelope,config}=setup(t);
  const key=join(dir,'key');
  execFileSync('ssh-keygen',['-q','-t','ed25519','-N','','-f',key,'-C','synthetic']);
  const pub=readFileSync(key+'.pub','utf8');
  const lookup=async (h,id)=>id==='1' && h==='a'?parseKeys(pub):[];
  function body(action,data,extra={}) {
    const b={account:'1',handle:'a',time:Date.now(),nonce:p.random(),action,data,...extra};
    const signature=execFileSync('ssh-keygen',['-Y','sign','-q','-f',key,'-n','lefttosolve-shield'],
      {input:p.requestText(b),encoding:'utf8'});
    return {...b,signature};
  }
  const env={SHIELD_SCOPES:'mo-1,mo-2',SHIELD:{fetch:r=>gateway(r,s,lookup)}};
  const post=payload=>forward(new Request(url,{method:'POST',body:JSON.stringify(payload)}),env);
  const e=envelope(), request=body('submit',e);
  assert.equal((await post(request)).status,200);
  assert.equal((await post(request)).status,409);
  assert.equal((await post(body('submit',e))).status,200);
  for(const [action,data] of [['publish',{id:e.id}],['claim',{id:e.id}],['submit',envelope('2')]]) {
    assert.ok(!(await post(body(action,data))).ok);
  }
  assert.equal((await post(body('submit',e,{time:1}))).status,400);
  assert.equal((await post(body('status',{id:e.id},{account:'2'}))).status,401);
  assert.equal((await post({...request,action:'withdraw'})).status,401);
  const other=envelope('2');
  s.admit(other);
  assert.equal((await post(body('withdraw',{id:other.id}))).status,404);
  assert.equal((await post(body('status',{id:other.id}))).status,404);
  const novel=p.seal(catalog,'1',catalog.targets.at(-1),files(synthetic,'statements/unannounced.lean'));
  s.admit(novel);
  const publicGet=query=>forward(new Request(url+query),env);
  for(const q of ['', '?problem=mo-1','?new=1','?after=0','?releases=mo-1','?published='+e.id,'?id='+e.id,'?action=history']) {
    const result=await publicGet(q);
    assert.match(result.headers.get('cache-control'),/no-store/);
    const text=await result.text();
    for(const sentry of [synthetic.trim(),e.id,e.tag,e.commitment,e.ciphertext,e.wrapped,'unannounced','proofs/','signature-not-here'])
      assert.equal(text.includes(sentry),false);
  }
  assert.deepEqual(await (await publicGet('?new=1')).json(),{pending:1,checking:0,verified:0,published:0});
  assert.equal(JSON.stringify(health(s)).includes(synthetic.trim()),false);
  assert.equal(JSON.stringify(s.all('SELECT * FROM objects')).includes(synthetic.trim()),false);
  env.SHIELD_SCOPES='mo-1';
  assert.equal((await publicGet('')).status,503);
  assert.equal((await post(body('submit',e))).status,503);
  assert.equal((await post(body('history',{}))).status,200);
  assert.equal((await post(body('withdraw',{id:e.id}))).status,200);
  assert.equal(s.get('SELECT COUNT(*) AS n FROM requests').n,2);
  config.enabled=false;
  assert.equal((await post(body('status',{id:e.id}))).status,200);
  assert.equal((await github('a','1',async u=>Response.json(u.includes('/keys')?[{key:pub}]:{login:'a',id:1}))).length,1);
  let count=0;
  assert.deepEqual(await github('a','1',async u=>Response.json(u.includes('/keys')?[{key:pub}]:{login:'a',id:++count})),[]);
  await assert.rejects(github('a','1',async()=>new Response(null,{status:503})));
});

test('legacy hold is durable before cursor advance, nested closure, disabled bypass and error suppression', async t=>{
  const {s}=setup(t);
  const rows=['mo-1','mo-1.R1','mo-1.R1.H2.R3.H1','mo-10','mo-3'].map((id,i)=>({pr:i+1,path:'proofs/'+id+'.lean',id}));
  const env={SHIELD_SCOPES:'mo-1,mo-2',SHIELD:{fetch:req=>gateway(req,s)}};
  await assert.rejects(partitionLedger({...env,SHIELD_SCOPES:'mo-1'},rows));
  assert.ok(reserved(scopes(env),'mo-1.R1.H1.R2.H3.R4'));
  for(let i=0;i<2;i++) assert.deepEqual(await partitionLedger(env,rows),{ready:rows.slice(3),held:3});
  assert.equal(health(s).held,3);
  assert.deepEqual(await partitionLedger({},rows),{ready:rows,held:0});
  await assert.rejects(partitionLedger({SHIELD_SCOPES:'mo-1'},rows));
  assert.equal((await forward(new Request(url),{})).status,503);
  for(const status of [200,302,404,409,502]) {
    const result=await forward(new Request(url),{...env,SHIELD:{fetch:async()=>new Response(synthetic,{status})}});
    assert.ok(!result.ok && !(await result.text()).includes(synthetic.trim()));
  }
  const safe={pending:1,checking:2,verified:0,published:2};
  assert.deepEqual(publicCounts({...safe,proof:synthetic}),safe);
  assert.equal(publicCounts({...safe,verified:'a'}),null);
});

test('all cross-route ties, partial coverage, missing revisions and withdrawals preserve review',t=>{
  const {review,target}=setup(t),scope=scopeOf(target);
  const now=Date.now(), local=[{id:'one',scope,state:'verified',seq:1,received:now-120000}];
  function cut(records,prior,extra={}) {
    return p.signed('history',{scope,prev:prior?p.hash('cut',prior):ZERO,through:now,complete:true,records,...extra},review.private);
  }
  const verdict=cuts=>reconcile(scope,local,cuts,review.public,now);
  assert.equal(verdict([cut([])]).provisional,false);
  assert.ok(verdict([cut([],null,{complete:false})]).provisional);
  assert.ok(verdict([cut([],null,{through:local[0].received})]).provisional);
  for(const source of ['pr','site','shadow','admin','historical','manual','batch','agent','webhook']) {
    const x={source,reference:p.random(),revision:p.random(),owner:p.random(),evidence:p.random(),
      earliest:now-180000,latest:now-1000,verdict:'verified'};
    const a=cut([x]);
    assert.ok(verdict([a]).holds.includes('cross_path'));
    assert.ok(verdict([a,cut([],a)]).holds.includes('missing'));
    assert.ok(verdict([a,cut([{...x,earliest:now-10000}],a)]).holds.includes('cross_path'));
    assert.ok(verdict([a,cut([{...x,verdict:'withdrawn'}],a)]).holds.includes('correction'));
    assert.throws(()=>verdict([{...a,records:[]}]));
    assert.throws(()=>verdict([a,a]));
  }
});

test('fixed-seed model checks equal-time races and 1000 inverted completion orders',t=>{
  const {review,target}=setup(t),scope=scopeOf(target);
  const now=Date.now(),received=now-2*DAY;
  let seed=23;
  const draw=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
  for(let i=0;i<1000;i++) {
    const model=Array.from({length:10},(_,i)=>({id:String(i),seq:i+1,received,scope,
      state:['invalid','withdrawn','retry','verified','queued','published'][draw(6)]}));
    const expected=model.filter(x=>['published','verified'].includes(x.state));
    const actual=reconcile(scope,model.slice().reverse(),[],review.public,now);
    assert.equal(actual.candidate,expected[0]?.id??null);
    assert.deepEqual(actual.eligible,expected.map(x=>x.id));
    const pending=model.filter(x=>['retry','queued'].includes(x.state) && x.seq<(expected[0]?.seq??Infinity));
    assert.deepEqual(actual.escalate,pending.map(x=>x.id));
    assert.equal(actual.holds.includes('earlier_pending'),!!pending.length);
  }
});

test('withdrawal floor and key readiness survive same-receipt-head restore',t=>{
  const {s,path,config,envelope,catalog}=setup(t,true);
  const e=envelope();
  s.admit(e);
  const snapshot=path+'.backup';
  s.db.prepare('VACUUM INTO ?').run(snapshot);
  const before=s.recovery();
  s.withdraw('1',e.id,p.random());
  const floor=s.recovery();
  assert.equal(before.chain,floor.chain);
  assert.throws(()=>new Store(snapshot,{...config,floor}));
  const restored=new Store(path,{...config,floor});
  assert.equal(restored.status('1',e.id).state,'withdrawn');
  restored.db.close();
  assert.equal(health(s).ready,true);
  config.revoked.push(p.digest(config.root));
  assert.equal(health(s).ready,false);
  config.revoked=[];
  config.signing=catalog.signing;
  assert.equal(health(s).ready,false);
});
