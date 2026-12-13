// Exercise actual site route functions with isolated identity/ledger adapters.
import {registerHooks} from 'node:module';
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {fixture} from './shield-fixture.mjs';
import {Store} from '../tools/shield/store.mjs';
import {gateway} from '../tools/shield/host.mjs';
import {DatabaseSync} from 'node:sqlite';
import {D1SubmitStore} from '../lib/submitstore.ts';
import {reserved, queueHolds, partitionLedger} from '../lib/shield.ts';

const env=globalThis.shieldEnv={};
const written=globalThis.shieldWrites=[];
const stubs={
  'server-only':'',
  'cloudflare:workers':'export const env=globalThis.shieldEnv;',
  'next/server':'export const NextResponse=Response;',
  '@/lib/db':`export const deskOnline=true, verdict2=x=>{globalThis.shieldWrites.push(x);return {ok:true}},
    logEvent=verdict2,registerReduction=verdict2,getStepsStrict=()=>[];`,
  '@/lib/catalog':'export const getProblem=id=>({id});',
  '@/lib/desk':"export const json=(obj,status=200)=>Response.json(obj,{status}),guarded=f=>f;",
  '@/lib/points':'export const mergeTime=()=>0,pointsAtMerge=()=>1,PHYSICS_POINTS_FROM=0,physicsPoints=null,points=null;',
  '@/lib/stepinfo':'export const reductionFile=null;',
  '@/lib/site':"export const REPO='example/fixture',SITE='https://fixture.invalid';",
  '@/lib/submitenv':'export const submitStore=()=>globalThis.shieldReceiptStore;',
  '@/lib/ghoidc':`export const verifyWorkflowToken=x=>x==="fixture"?{repository:"example/fixture"}:
    x==="batch"?{repository:"example/fixture",workflow_ref:"example/fixture/.github/workflows/batch-pr.yml@refs/heads/main"}:null;`,
  '@/lib/team':'export const creditCandidates=()=>[],verdict3=null;',
  '@/lib/snippet':'export const stripComments=null,usedNotes=null;',
  '@/lib/deskoffline':'export const dbDown=false;',
  '@/lib/mergedsource':'export const claimedSource=()=>null,mergedSource=()=>{throw Error("unexpected lookup")};',
  '@/lib/ledger':'export {normalizeEntry} from "@/lib/ledgercore"; export const readLedger=()=>({list:[]}),upsertLedger=xs=>{globalThis.shieldWrites.push(...xs);return {changed:xs.length}};',
};
registerHooks({
  resolve(name,ctx,next) {
    if(Object.hasOwn(stubs,name)) return {shortCircuit:true,url:'stub:'+name,format:'module'};
    if(name.startsWith('@/')) return next(new URL('../'+name.slice(2)+'.ts',import.meta.url).href,ctx);
    return next(name,ctx);
  },
  load(url,ctx,next) {
    if(url.startsWith('stub:')) return {shortCircuit:true,format:'module',source:stubs[url.slice(5)]};
    return next(url,ctx);
  }
});
const {GET}=await import('../app/api/shield/route.ts');
const {POST:verdict}=await import('../app/api/verdict/route.ts');
const {POST:ledger}=await import('../app/api/ledger/route.ts');
const url='https://fixture.invalid/api/shield';
const request=(body,headers={})=>new Request(url,{method:'POST',headers,body:JSON.stringify(body)});
test('off by default, merged PR, admin replay, nested and mixed ledger routes',async t=>{
  const f=fixture(), s=new Store(':memory:',f.config);
  t.after(()=>s.db.close());
  assert.equal((await GET(new Request(url))).status,503);
  env.SHIELD={fetch:r=>gateway(r,s)};
  env.SHIELD_SCOPES='mo-1,mo-2';
  assert.equal((await GET(new Request(url))).status,200);
  const record={kind:'proof',handle:'fixture',agent:null,model:null,merged_at:'2026-01-02T00:00:00.000Z',polarity:'proof',hyps:null};
  const a={...record,pr:100,path:'proofs/mo-1.R1.H2.lean',id:'mo-11'}; // normalized from the actual path
  const b={...record,pr:200,path:'proofs/mo-11.lean',id:'mo-11'};
  assert.equal((await ledger(request({entries:[a,b]}))).status,401);
  const malformed={...a,path:'proofs/mo-1.lean',merged_at:'unknown'};
  assert.equal((await ledger(request({entries:[b,malformed],oidc:'fixture'}))).status,503);
  assert.deepEqual(written,[]);
  const result=await (await ledger(request({entries:[a,b],oidc:'fixture'}))).json();
  assert.equal(result.held,1);
  assert.deepEqual(written,[b]);
  assert.equal(s.get('SELECT COUNT(*) AS n FROM legacy_holds').n,1);
  assert.equal(s.get('SELECT problem FROM legacy_holds').problem,'mo-1.R1.H2');
  const pr={oidc:'fixture',pr:100,merged:true,base:'main',mergeSha:'a'.repeat(40),
    files:[{filename:a.path,status:'added'}],url:'https://github.com/example/fixture/pull/100'};
  assert.equal((await verdict(request(pr))).status,503);
  process.env.OMA_VERDICT_SECRET='synthetic';
  const admin={problem:'mo-1',handle:'mock',pr:pr.url,verdict:'accepted'};
  assert.equal((await verdict(request(admin,{'x-oma-secret':'synthetic'}))).status,503);
  assert.deepEqual(written,[b]);
  delete env.SHIELD;
  assert.equal((await verdict(request(pr))).status,503);
  assert.equal((await ledger(request({entries:[a,b],oidc:'fixture'}))).status,503);
  delete env.SHIELD_SCOPES;
  assert.equal((await verdict(request(admin,{'x-oma-secret':'synthetic'}))).status,200);
  assert.equal(written.at(-1).problem,'mo-1');
  const disabled=await (await ledger(request({entries:[b,malformed],oidc:'fixture'}))).json();
  assert.equal(disabled.accepted,1);
  assert.equal(disabled.rejected,1);
});

test('active reservations close ancestors and siblings, lost acknowledgements and conflicting replays never clear a PR',async t=>{
  const tree=new Set(['x.R9.H1.R1.H2']);
  for(const name of ['x','x.R9','x.R9.H1','x.R9.H3','x.R1.H2.R1.H3']) assert.ok(reserved(tree,name));
  for(const name of ['xx','x1','x.other','x.R9A']) assert.ok(!reserved(tree,name));
  const s=new Store(':memory:',fixture().config);
  t.after(()=>{s.db.close(); delete env.SHIELD; delete env.SHIELD_SCOPES; delete globalThis.shieldReceiptStore;});
  const normal={fetch:r=>gateway(r,s)};
  env.SHIELD_SCOPES='mo-1,mo-2';
  const a={pr:101,id:'mo-2',path:'proofs/mo-2.lean'};
  const b={pr:202,id:'mo-3',path:'proofs/mo-3.lean'};
  env.SHIELD={fetch:async r=>{await gateway(r,s);throw Error('ack lost');}};
  await assert.rejects(partitionLedger(env,[a,b]));
  env.SHIELD={fetch:async()=>new Response(null,{status:204})};
  await assert.rejects(partitionLedger(env,[b]));
  env.SHIELD=normal;
  assert.deepEqual(await partitionLedger(env,[a,b]),{ready:[b],held:1});
  assert.equal(s.get('SELECT COUNT(*) AS n FROM legacy_holds').n,1);
  await assert.rejects(partitionLedger(env,[{...b,pr:a.pr}]));
  await assert.rejects(partitionLedger(env,[{...a,pr:303},{...b,pr:303}]));
  await assert.rejects(partitionLedger(env,[{...a,id:b.id}]));
  const before=written.length;
  const post=(path,pr=101)=>verdict(request({oidc:'batch',merged:true,base:'main',mergeSha:'a'.repeat(40),
    files:[{filename:path,status:'added'}],url:'https://github.com/example/fixture/pull/'+pr+'#'+path,pr}));
  assert.equal((await post('statements/mo-3.lean')).status,503);
  assert.equal((await post('reductions/mo-2.R8.lean',401)).status,503);
  globalThis.shieldReceiptStore={receiptForCredit:seq=>({seq,state:'landed',landedSha:'a'.repeat(40),
    handle:'fiction',path:a.path,content:'do not persist',gitBlob:'0'.repeat(40)})};
  const batch={oidc:'batch',receipt:12,mergeSha:'a'.repeat(40)};
  assert.equal((await verdict(request(batch))).status,503);
  assert.equal((await verdict(request(batch))).status,503);
  const held=s.all('SELECT entry FROM legacy_holds WHERE json_extract(entry,\'$.receipt\')=12');
  assert.equal(held.length,1);
  assert.ok(!held[0].entry.includes('do not persist'));
  env.SHIELD_SCOPES='mo-1';
  assert.equal((await post('statements/mo-3.lean',404)).status,503);
  assert.equal(written.length,before);
  env.SHIELD_SCOPES='mo-1,mo-2';
  assert.equal((await post('statements/mo-3.lean',404)).status,200);
  assert.equal(written.length,before+1);
});

test('landed site obligations stay owed during review, and successful credits are immutable',async t=>{
  const s=new Store(':memory:',fixture().config),db=new DatabaseSync(':memory:');
  t.after(()=>{s.db.close();db.close();});
  const binding={SHIELD_SCOPES:'mo-1,mo-2',SHIELD:{fetch:r=>gateway(r,s)}};
  const prepare=(sql,...args)=>({
    bind:(...values)=>prepare(sql,...values),
    all:()=>({results:db.prepare(sql).all(...args)}),first:()=>db.prepare(sql).get(...args),
    run:()=>({meta:db.prepare(sql).run(...args)}),
  });
  const store=new D1SubmitStore({prepare,batch:ss=>ss.map(s=>s.run())},{creditHolds:rows=>queueHolds(binding,rows)});
  await store.init();
  for(const [seq,path] of [[1,'proofs/mo-1.R1.H3.lean'],[2,'proofs/mo-10.lean'],[3,'statements/mo-1.lean']]) {
    db.prepare("INSERT INTO sub_receipts VALUES (?,'t','a',?,'b','c','s','d','e','f')").run(seq,path);
    db.prepare("INSERT INTO sub_queue(seq,submission,state,updated_at,credit) VALUES (?,'s','landed','t',?)")
      .run(seq,seq===3?'ok':'owed');
  }
  const status=()=>db.prepare('SELECT credit FROM sub_queue ORDER BY seq').all().map(r=>r.credit);
  const now=new Date();
  for(const credit of ['ok','refused','held','withheld']) {
    await store.credit([1,2,3].map(seq=>({seq,credit,due:'2099-12-10T00:00:00Z'})),now);
    assert.deepEqual(status(),['owed','ok','ok']);
    assert.equal(Date.parse(db.prepare('SELECT credit_due FROM sub_queue WHERE seq=1').get().credit_due),+now+7200000);
  }
  await assert.rejects(store.credit([{seq:999,credit:'ok'}],now));
  delete binding.SHIELD;
  await assert.rejects(store.credit([{seq:1,credit:'ok'}],now));
  assert.deepEqual(status(),['owed','ok','ok']);
});
