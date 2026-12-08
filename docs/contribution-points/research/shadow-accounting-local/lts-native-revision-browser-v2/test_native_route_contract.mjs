// Run the actual frozen Next.js GET handler (only module resolution replaced)
// with the verbatim native selector and a deterministic reader test double.
// This qualifies HTTP query/response boundaries, not the live site or database.
import assert from 'node:assert/strict';
import test from 'node:test';
import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync,mkdtempSync,rmSync,cpSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join,dirname} from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';
const here=dirname(fileURLToPath(import.meta.url));
const routeSource=readFileSync(process.env.LTS_NATIVE_ROUTE??join(here,'testdata/frozen/route.ts'),'utf8');
const expectedBlob='d7613cd5992dd1fa60027b4173af8e8b1c08088d';
const bytes=Buffer.from(routeSource);assert.equal(createHash('sha1').update(`blob ${bytes.length}\0`).update(bytes).digest('hex'),expectedBlob,'Frozen route source changed');
const excerpt=readFileSync(join(here,'testdata/frozen/selector.ts'),'utf8');
// During the user's qualification, derive all executable selector definitions
// from the actual prepared read-model source and require byte equality with
// the excerpt used in offline reproduction. No production source edits.
if(process.env.LTS_NATIVE_READ_MODEL){
  const actual=readFileSync(process.env.LTS_NATIVE_READ_MODEL,'utf8');
  const take=(a,b)=>{const start=actual.indexOf(a);assert.ok(start>=0&&actual.indexOf(a,start+a.length)<0,a);const end=actual.indexOf(b,start);assert.ok(end>start,b);return actual.slice(start,end).trimEnd()};
  const selectors=take('export const statusLabels = {','export const accountingLabels = {')+'\n'+['const id = ','const handle = ','const cursor = ','const kind = '].map(a=>take(a,'\n')).join('\n')+'\n'+take('export function parseSelector(','export function selectorParams(')+'\n';
  assert.equal(selectors,excerpt,'Frozen selector definitions changed');
}
const dir=mkdtempSync(join(tmpdir(),'lts-revision-route-contract-'));
const replace=(s,a,b)=>{assert.equal(s.split(a).length,2,a);return s.replace(a,b)};
writeFileSync(join(dir,'route.ts'),replace(replace(routeSource,'"@/lib/recognition/read-model"','"./selector.ts"'),'"@/lib/recognition/read"','"./reader.mjs"'));
writeFileSync(join(dir,'selector.ts'),excerpt);
writeFileSync(join(dir,'reader.mjs'),`export const calls=[];let enabled=true;let response;export function configure(next,active=true){calls.length=0;response=next;enabled=active;}export function recognitionEnabled(){return enabled;}export async function readRecognition(selector){calls.push(selector);return response;}`);
const {GET}=await import(pathToFileURL(join(dir,'route.ts')));const reader=await import(pathToFileURL(join(dir,'reader.mjs')));
test.after(()=>rmSync(dir,{recursive:true,force:true}));
const origin='http://127.0.0.1:12345';
const work='expansion:'+ 'a'.repeat(64), target='fixture-target', person='fixture-prover';
const cut={epoch:7,generation:9,digest:'b'.repeat(64),expiresAt:'2099-12-31T23:59:59Z'};
const snapshot={schema:'lts.recognition.public.v3',mode:'recognition',cut,records:[{id:work,targetId:target}],nextCursor:null};
const available={status:'available',snapshot};
async function request(q,status,body){const response=await GET(new Request(origin+'/api/recognition?'+q));assert.equal(response.status,status,q);assert.equal(response.headers.get('cache-control'),'private, no-store');assert.equal(response.headers.get('x-robots-tag'),'noindex, nofollow');assert.deepEqual(await response.json(),body,q)}
const invalid={error:'Invalid recognition query'},unavailable={error:'Unavailable'};
// Exercise the exact browser helper against the actual handler (reader alone
// remains a test double). This would catch the original incorrect helper even
// if the standalone route assertions above were all correct.
assert.ok(process.env.LTS_BASE_BROWSER_PACKAGE&&process.env.LTS_BASE_BROWSER_CONTROLS);
cpSync(process.env.LTS_BASE_BROWSER_CONTROLS,join(dir,'recognition-native-browser-controls.mjs'));
cpSync(join(process.env.LTS_BASE_BROWSER_PACKAGE,'additions/tests/fixtures/recognition-continuous-browser-checks.mjs'),join(dir,'recognition-continuous-browser-checks.mjs'));
cpSync(join(here,'additions/tests/fixtures/recognition-revision-browser-checks.mjs'),join(dir,'recognition-revision-browser-checks.mjs'));
const {exactCutAPI,restrictedAPI,withdrawnAPI,exactRecordAPI}=await import(pathToFileURL(join(dir,'recognition-revision-browser-checks.mjs')));
const adapter={request:{get:async url=>{const r=await GET(new Request(url));return {status:()=>r.status,headers:()=>Object.fromEntries(r.headers),json:()=>r.json()};}}};
const record={id:work,targetId:target,contributors:[{handle:person}]};const state={cut,records:[record]};
const full={...snapshot,records:[record]};
test('actual route reproduces initial full work 400 without reading',async()=>{reader.configure(available);await request('view=work&id='+encodeURIComponent(work)+'&limit=1',400,invalid);assert.deepEqual(reader.calls,[])});
test('actual route refuses full catalogue and unscoped list',async()=>{reader.configure(available);for(const q of ['view=list&limit=4','limit=1',''])await request(q,400,invalid);assert.deepEqual(reader.calls,[])});
test('actual work cut-only query is accepted and does not expose records',async()=>{reader.configure(available);await request('view=work&id='+encodeURIComponent(work)+'&limit=1&check=1',200,{cut});assert.deepEqual(reader.calls,[{view:'work',id:work,limit:1}])});
test('actual list cut-only query is accepted and drops pagination',async()=>{reader.configure(available);await request('view=list&limit=4&check=1',200,{cut});assert.deepEqual(reader.calls,[{view:'list',id:undefined,limit:1}])});
test('actual target and contributor full reads remain permitted and scoped',async()=>{reader.configure(available);await request('view=target&id='+target+'&limit=4',200,snapshot);await request('view=contributor&id='+person+'&limit=4',200,snapshot);assert.deepEqual(reader.calls,[{view:'target',id:target,limit:4},{view:'contributor',id:person,limit:4}])});
test('actual route rejects malformed checks, duplicates, cursors and excessive limits',async()=>{reader.configure(available);for(const q of ['view=work&id='+work+'&check=0','view=work&id='+work+'&check=1&check=1','view=work&id='+work+'&limit=2&check=1','view=target&id='+target+'&limit=5','view=contributor&id='+person+'&cursor=x&limit=4','view=contributor&id='+person+'&id=other&limit=4','view=work&id='+work+'&check=1&bogus=1'])await request(q,400,invalid);assert.deepEqual(reader.calls,[])});
test('actual withdrawal is 503 for valid queries and 400 for forbidden full reads',async()=>{reader.configure({status:'unavailable'});for(const q of ['view=work&id='+work+'&limit=1&check=1','view=list&limit=4&check=1','view=target&id='+target+'&limit=4','view=contributor&id='+person+'&limit=4','view=contributor&id='+person+'&limit=4&check=1'])await request(q,503,unavailable);for(const q of ['view=list&limit=4','view=work&id='+work+'&limit=1'])await request(q,400,invalid);assert.equal(reader.calls.length,5)});
test('actual missing, stale and disabled responses never expose payloads',async()=>{reader.configure({status:'missing',snapshot});await request('view=work&id='+work+'&check=1',404,unavailable);reader.configure({status:'stale-cursor',snapshot});await request('view=target&id='+target+'&limit=4',409,unavailable);reader.configure(available,false);await request('view=target&id='+target+'&limit=4',404,unavailable);assert.deepEqual(reader.calls,[])});

test('browser helpers use the real route correctly at every live read boundary',async()=>{
  reader.configure({status:'available',snapshot:full});
  for(const [view,id] of [['work',work],['list',null]]){await exactCutAPI(adapter,origin,state,view,id);await restrictedAPI(adapter,origin,view,id);}
  for(const [view,id] of [['target',target],['contributor',person]])await exactRecordAPI(adapter,origin,state,view,id);
  assert.deepEqual(reader.calls,[{view:'work',id:work,limit:1},{view:'list',id:undefined,limit:1},{view:'target',id:target,limit:4},{view:'contributor',id:person,limit:4}]);
  await assert.rejects(()=>exactRecordAPI(adapter,origin,state,'work',work),/Only scoped full record reads/);
});
test('browser withdrawal helpers retain denial and fail-closed checks for all views',async()=>{
  reader.configure({status:'unavailable'});for(const [view,id] of [['work',work],['list',null],['target',target],['contributor',person]])await withdrawnAPI(adapter,origin,view,id);assert.equal(reader.calls.length,6);
  reader.configure({status:'available',snapshot:full});await assert.rejects(()=>withdrawnAPI(adapter,origin,'work',work));
});
test('browser helpers reject stale cut, wrong scoped records and leaked cut payloads',async()=>{
  reader.configure({status:'available',snapshot:{...full,cut:{...cut,epoch:6}}});await assert.rejects(()=>exactCutAPI(adapter,origin,state,'work',work));
  reader.configure({status:'available',snapshot:{...full,records:[{...record,id:'other'}]}});await assert.rejects(()=>exactRecordAPI(adapter,origin,state,'target',target));
  const leaky={request:{get:async()=>({status:()=>200,headers:()=>({'cache-control':'private, no-store'}),json:async()=>({cut,records:[record]})})}};await assert.rejects(()=>exactCutAPI(leaky,origin,state,'work',work));
});
