// Exercise actual site route functions with isolated identity/ledger adapters.
import {registerHooks} from 'node:module';
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {fixture} from './shield-fixture.mjs';
import {Store} from '../tools/shield/store.mjs';
import {gateway} from '../tools/shield/host.mjs';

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
  '@/lib/points':'export const mergeTime=()=>0,pointsAtMerge=()=>1;',
  '@/lib/steps':'export const STEP_RE=/none/,REDUCTION_FILE_RE=/none/,parseStep=null,reductionHypotheses=null,reductionModule=null;',
  '@/lib/stepinfo':'export const reductionFile=null;',
  '@/lib/site':"export const REPO='example/fixture',SITE='https://fixture.invalid';",
  '@/lib/submitenv':'export const submitStore=()=>null;',
  '@/lib/ghoidc':'export const verifyWorkflowToken=x=>x==="fixture"?{repository:"example/fixture"}:null;',
  '@/lib/team':'export const creditCandidates=()=>[],verdict3=null;',
  '@/lib/snippet':'export const stripComments=null,usedNotes=null;',
  '@/lib/deskoffline':'export const dbDown=false;',
  '@/lib/mergedsource':'export const claimedSource=()=>null,mergedSource=()=>{throw Error("unexpected lookup")};',
  '@/lib/ledger':'export const normalizeEntry=x=>x,readLedger=()=>({list:[]}),upsertLedger=xs=>{globalThis.shieldWrites.push(...xs);return {changed:xs.length}};',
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
  const a={pr:100,path:'proofs/mo-1.R1.H2.lean',id:'mo-1.R1.H2'};
  const b={pr:200,path:'proofs/mo-11.lean',id:'mo-11'};
  assert.equal((await ledger(request({entries:[a,b]}))).status,401);
  const result=await (await ledger(request({entries:[a,b],oidc:'fixture'}))).json();
  assert.equal(result.held,1);
  assert.deepEqual(written,[b]);
  assert.equal(s.get('SELECT COUNT(*) AS n FROM legacy_holds').n,1);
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
});
