import test from 'node:test';
import assert from 'node:assert/strict';
import {mkdtempSync, rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fixture} from './shield-fixture.mjs';
import {Store} from '../tools/shield/store.mjs';
import {BUNDLE, hash, random, seal, signed} from '../tools/shield/protocol.mjs';
import {health} from '../tools/shield/operations.mjs';

function stores(t) {
  const f=fixture(), {config,target}=f;
  const dir=mkdtempSync(join(tmpdir(),'shield-recovery-'));
  const path=join(dir,'private.db');
  const open=(create=false,floor)=>{
    const s=new Store(path,floor?{...config,floor}:config,create);
    t.after(()=>{if(s.db.isOpen) s.db.close();});
    return s;
  };
  t.after(()=>rmSync(dir,{recursive:true,force:true}));
  const s=open(true), peer=open();
  const submit=i=>s.admit(seal(config.catalog,String(i),target,[{path:'proofs/mo-1.lean',content:'-- '+i}])).receipt.id;
  return {...f,s,peer,open,submit,policy:{image:config.images[0]}};
}

test('interrupted claim or verdict batches roll back every affected job and event',async t=>{
  const {s,peer,open,submit,policy}=stores(t);
  const ids=[1,2,3].map(submit), original=s.recovery();
  for(const n of [0,17,1.5,'1']) await assert.rejects(s.workBatch(()=> 'verified',policy,n));
  for(const state of ['checking','verified']) {
    s.db.exec(`CREATE TEMP TRIGGER fail BEFORE UPDATE ON jobs
      WHEN NEW.id='${ids[1]}' AND NEW.state='${state}' BEGIN SELECT RAISE(ABORT,'interruption'); END`);
    await assert.rejects(s.workBatch(()=> 'verified',policy,3),/interruption/);
    s.db.exec('DROP TRIGGER temp.fail');
    if(state==='checking') assert.deepEqual(peer.recovery(),original);
  }
  const leases=peer.all('SELECT id,token,state,tries FROM jobs');
  assert.ok(leases.every(row=>row.state==='checking' && row.tries===1));
  assert.equal(new Set(leases.map(row=>row.token)).size,3);
  assert.equal(peer.recovery().actions.events.count,6);
  s.db.close();
  t.mock.timers.enable({apis:['Date'],now:Date.now()});
  t.mock.timers.tick(3600001);
  const recovered=open(false,peer.recovery());
  const seen=[];
  assert.deepEqual(await recovered.workBatch(({files})=>{
    seen.push(files[0].content);
    return 'verified';
  },policy,3),{claimed:3,finished:3});
  assert.deepEqual(seen,['-- 1','-- 2','-- 3']);
  for(const lease of leases) assert.equal(peer.finish(lease,'invalid',policy.image),false);
  assert.equal(peer.recovery().actions.events.count,12);
  assert.equal(health(recovered,true).errors,0);
});

test('lease, withdrawal and priority races cannot turn checker order into receipt order',async t=>{
  const {s,peer,submit,policy}=stores(t);
  const [a,b,c,d]=[1,2,3,4].map(submit);
  const seen=[];
  const result=await s.workBatch(async ({files})=>{
    seen.push(files[0].content);
    assert.equal(s.db.isTransaction,false);
    if(seen.length===1) {
      peer.withdraw('1',a);
      peer.withdraw('2',b);
      assert.equal(await peer.work(()=> 'verified',policy),true);
      assert.equal(peer.priority(d).candidate,d);
      assert.ok(peer.priority(d).holds.includes('earlier_pending'));
    }
    return 'verified';
  },policy,3);
  assert.deepEqual(result,{claimed:3,finished:1});
  assert.deepEqual(seen,['-- 1','-- 3']);
  assert.equal(peer.priority(d).candidate,c);
  assert.deepEqual(peer.priority(d).eligible,[c,d]);
  assert.equal(peer.status('1',a).state,'withdrawn');
  assert.equal(peer.status('2',b).state,'withdrawn');
  assert.equal(health(peer,true).errors,0);
});

test('validation binds approval and a policy change applies to the whole unfinished batch',async t=>{
  const {s,config,submit,policy}=stores(t);
  const [a,b,c,d]=[1,2,3,4].map(submit);
  assert.ok(await s.work(()=> 'verified',policy));
  config.requireValidation=true;
  assert.throws(()=>s.approval(a));
  const validation=random();
  assert.ok(await s.work(()=>({result:'verified',validation}),policy));
  const evidence=JSON.parse(s.get('SELECT evidence FROM jobs WHERE id=?',b).evidence);
  assert.equal(evidence.validation,validation);
  assert.equal(s.approval(b).verification,hash('check',evidence));
  assert.ok(await s.work(()=> 'verified',policy));
  assert.equal(s.status('3',c).state,'review');
  const lease=s.claim();
  assert.equal(lease.id,d);
  assert.throws(()=>s.finish(lease,'verified',policy.image));
  s.finish(lease,'review',policy.image);
  const ids=[5,6].map(submit);
  await s.workBatch(({files})=>{
    if(files[0].content==='-- 6') config.images=[];
    return {result:'verified',validation};
  },policy,2);
  assert.ok(ids.every(id=>s.get('SELECT state FROM jobs WHERE id=?',id).state==='review'));
});

test('unsupported packages stay held before checker dispatch, including signed retries',async t=>{
  const {s,config,target,authority,review,policy}=stores(t);
  const {signature,...base}=config.catalog;
  const catalog=config.catalog=signed('catalog',{...base,bundles:BUNDLE},authority.private);
  const packages=[
    seal(catalog,'1',catalog.targets.at(-1),[{path:'statements/anonymous.lean',content:'-- statement'}]),
    seal(catalog,'2',target,[
      {path:'proofs/mo-1.lean',content:'import ShieldSupport.One\n-- proof'},
      {path:'ShieldSupport/One.lean',content:'-- support'},
    ]),
  ];
  let dispatches=0;
  for(const e of packages) {
    const {id}=e;
    assert.equal(s.admit(e).state,'review');
    function retry() {
      const {leaf,serial}=s.get('SELECT leaf,max(serial) AS serial FROM receipts JOIN events USING(id) WHERE id=?',id);
      s.decision(id,signed('review',{id,leaf,serial,action:'retry'},review.private));
    }
    retry();
    assert.equal(await s.work(()=>{dispatches++;return 'verified';},policy),true);
    assert.equal(s.status(e.account,id).state,'review');
    retry();
    const claim=s.claim();
    for(const result of ['verified','invalid']) assert.throws(()=>s.finish(claim,result,policy.image));
    assert.equal(s.finish(claim,'review',policy.image),true);
    assert.throws(()=>s.approval(id));
  }
  assert.equal(dispatches,0);
  assert.equal(health(s,true).errors,0);
});

test('a concurrent admission cannot split one recovery snapshot across two heads',t=>{
  const {s,peer,submit,config,target}=stores(t);
  submit(1);
  const before=s.recovery(), head=s.head.bind(s);
  s.head=()=>{
    peer.admit(seal(config.catalog,'2',target,[{path:'proofs/mo-1.lean',content:'-- new'}]));
    return head();
  };
  assert.deepEqual(s.recovery(),before);
  s.head=head;
  assert.equal(s.recovery().seq,2);
  assert.deepEqual(s.recovery(),s.transaction(()=>s.recovery()));
  assert.equal(s.get('PRAGMA busy_timeout').timeout,15000);
  assert.equal(s.get('PRAGMA fullfsync').fullfsync,1);
  assert.equal(s.get('PRAGMA synchronous').synchronous,2);
});

test('freshness expires while acquiring the admission lock and rolls back the nonce',t=>{
  const {s,config,target}=stores(t);
  const time=Date.now(),nonce=random();
  t.mock.timers.enable({apis:['Date'],now:time});
  config.witnessUntil=time+100;
  const e=seal(config.catalog,'1',target,[{path:'proofs/mo-1.lean',content:'-- submission'}]);
  const transaction=s.transaction.bind(s);
  s.transaction=fn=>transaction(()=>{t.mock.timers.tick(101);return fn();});
  assert.throws(()=>s.admit(e,random(),{nonce,time}),err=>err.status===503);
  assert.equal(s.head().seq,0);
  assert.equal(s.get('SELECT count(*) AS n FROM nonces').n,0);
  config.witnessUntil=time+1000;
  assert.equal(s.admit(e,random(),{nonce,time}).receipt.seq,1);
});

test('the second authenticated opening sees key loss even after a successful batch check',async t=>{
  const {s,config,submit,policy}=stores(t);
  const ids=[1,2].map(submit);
  const [key]=Object.keys(config.decrypt), original=config.decrypt[key];
  const result=await s.workBatch(({files})=>{
    if(files[0].content==='-- 2') delete config.decrypt[key];
    return 'verified';
  },policy,2);
  assert.deepEqual(result,{claimed:2,finished:2});
  config.decrypt[key]=original;
  assert.ok(ids.every(id=>s.get('SELECT state FROM jobs WHERE id=?',id).state==='review'));
  assert.equal(health(s,true).errors,0);
});

test('expired batch outcomes cannot win, even when no newer lease has been taken',async t=>{
  const {s,config,submit,policy}=stores(t);
  [1,2].map(submit);
  t.mock.timers.enable({apis:['Date'],now:Date.now()});
  let attempts=0;
  const late=await s.workBatch(()=>{
    attempts++;
    t.mock.timers.tick(3600000);
    return 'verified';
  },policy,2);
  assert.deepEqual(late,{claimed:2,finished:0});
  assert.equal(attempts,1);
  assert.equal(health(s).lapsed,2);
  assert.deepEqual(await s.workBatch(()=> 'verified',policy,2),{claimed:2,finished:2});
  assert.equal(s.activity(config.catalog.targets[0].problem).verified,2);
});

test('automatic database rollback preserves the first error and leaves a reusable connection',t=>{
  const {s,submit}=stores(t);
  s.db.exec("CREATE TEMP TRIGGER fail BEFORE INSERT ON events BEGIN SELECT RAISE(ROLLBACK,'interruption'); END");
  assert.throws(()=>submit(1),/interruption/);
  assert.equal(s.db.isTransaction,false);
  assert.equal(s.recovery().actions.events.count,0);
  s.db.exec('DROP TRIGGER temp.fail');
  submit(1);
  assert.equal(s.head().seq,1);
});

test('a complete priority projection remains provisional without source comparison custody',async t=>{
  const {s,config,submit,review,policy}=stores(t);
  config.requireValidation=true;
  const id=submit(1);
  assert.ok(await s.work(()=>({result:'verified',validation:random()}),policy));
  const {scope}=s.get('SELECT scope FROM receipts WHERE id=?',id);
  t.mock.timers.enable({apis:['Date'],now:Date.now()+60001});
  const cut=signed('history',{scope,prev:'0'.repeat(64),through:Date.now(),complete:true,records:[]},review.private);
  config.histories={[scope]:hash('cut',cut)};
  const result=s.priority(id,[cut]);
  assert.equal(result.candidate,id);
  assert.equal(result.postingAuthorized,false);
  assert.equal(result.provisional,true);
  assert.deepEqual(result.holds,['comparison']);
});
