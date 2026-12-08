import assert from 'node:assert/strict';
import {readFileSync,writeFileSync,existsSync,renameSync} from 'node:fs';
import {join} from 'node:path';
import {confirmedNavigation,visiblePublicationState,detailSelector,catalogueSelector} from './recognition-native-browser-controls.mjs';
import {awaitFile,exactCut,assertVisibleDetail,pathFor,points} from './recognition-continuous-browser-checks.mjs';
export const stages=[[1000,1000,1,1],[1000,1300,2,2],[300,600,2,3],[300,600,2,4],[1000,1300,2,5],[0,300,2,6]];
const actions=['advance-successor','settle-decrease','transfer-ownership','restore-amount','reverse-award','withdraw','finish'];
const shares=[[['github:101',500],['github:202',500]],[['github:101',500],['github:202',500]],[['github:101',150],['github:202',150]],[['github:101',300]],[['github:101',1000]],[]];
const digest=/^[a-f0-9]{64}$/;
const normalize=s=>s.replace(/\s+/gu,' ').trim();
const allocationPairs=r=>r.valuation.allocations.map(a=>[a.contributorId,a.amountMinor]).sort((a,b)=>a[0].localeCompare(b[0]));
export function verifyStage(s,n,prior=null){
  assert.equal(s.stage,n);assert.equal(s.earned,false);
  if(n===7){assert.deepEqual(s,{stage:7,status:'withdrawn',earned:false});return s}
  const [amount,total,count,movements]=stages[n-1];assert.deepEqual([s.totalMinor,s.recordCount,s.movements],[total,count,movements]);
  assert.equal(s.records.length,count);assert.equal(new Set(s.records.map(r=>r.id)).size,count);const head=s.records.find(r=>r.id===s.workId);assert.ok(head);
  assert.equal(head.valuation.amountMinor,amount);assert.deepEqual(allocationPairs(head),shares[n-1]);assert.equal(head.status,n<=2?'recognized':'corrected');
  assert.equal(head.valuation.band==='reversed',n===6);assert.equal(head.evidence.length,n<=2?0:n-1);
  if(n>=3){assert.deepEqual(head.contributors.map(c=>c.id).sort(),['github:101','github:202']);assert.equal(head.valuation.explanation.length,n);assert.equal(head.valuation.explanation.at(-1).label,'Point status');
    for(let i=0;i<head.evidence.length;i++){const stage=i===0?0:i+1;const label=i===0?'Original hypothetical award':`Revision ${i}`;
      const a=shares[stage].map(([id,m])=>`${id}=${points(m)}`).join(', ')||'none';assert.deepEqual(head.valuation.explanation[i],{label,detail:`${points(stages[stage][0])} hypothetical points; allocations: ${a}.`});
      const e=head.evidence[i];assert.equal(e.label,label);assert.match(e.id,digest);assert.equal(e.url,null);assert.match(e.summary,new RegExp(`^Exact movement ${e.id}; valuation [a-f0-9]{64}\\.$`));}
    assert.equal(new Set(head.evidence.map(e=>e.id)).size,head.evidence.length);assert.ok(head.evidence.at(-1).summary.endsWith(`valuation ${head.valuation.resultDigest}.`));
  }
  let sum=0;const balances={};for(const r of s.records){const v=r.valuation;assert.equal(r.earned,false);assert.equal(r.provenance,'synthetic');assert.match(v.resultDigest,digest);assert.ok(Number.isSafeInteger(v.amountMinor)&&v.amountMinor>=0);assert.equal(v.allocations.reduce((a,x)=>a+x.amountMinor,0),v.amountMinor);assert.equal(new Set(v.allocations.map(a=>a.contributorId)).size,v.allocations.length);sum+=v.amountMinor;
    for(const a of v.allocations){assert.ok(r.contributors.some(c=>c.id===a.contributorId));assert.ok(Number.isSafeInteger(a.amountMinor)&&a.amountMinor>0);balances[a.contributorId]=(balances[a.contributorId]??0)+a.amountMinor;}
    if(r.id!==s.workId){assert.equal(v.amountMinor,300);assert.equal(r.status,'recognized');}
  }assert.equal(sum,total);assert.deepEqual(balances,s.balances);assert.equal(new Set(s.records.map(r=>r.valuation.resultDigest)).size,count);
  assert.ok(Number.isSafeInteger(s.cut.epoch)&&s.cut.epoch>0&&Number.isSafeInteger(s.cut.generation)&&s.cut.generation>0&&digest.test(s.cut.digest));
  if(prior){assert.equal(n,prior.stage+1);assert.equal(s.workId,prior.workId);assert.ok(s.cut.epoch>prior.cut.epoch);assert.notEqual(s.cut.digest,prior.cut.digest);const old=prior.records.find(r=>r.id===s.workId);
    for(const r of prior.records.filter(r=>r.id!==s.workId))assert.deepEqual(s.records.find(x=>x.id===r.id),r);
    for(const k of ['id','targetId','category','capturedAt'])assert.deepEqual(head[k],old[k]);
    if(n===2)assert.deepEqual(head,old);else{assert.notEqual(head.valuation.resultDigest,old.valuation.resultDigest);assert.deepEqual(head.evidence.slice(0,old.evidence.length),old.evidence);if(old.evidence.length)assert.deepEqual(head.valuation.explanation.slice(0,old.evidence.length),old.valuation.explanation.slice(0,old.evidence.length));}
  }return s;
}
export async function advance(dir,stage,prior){
  const cmd=actions[stage-1];assert.ok(cmd);const path=join(dir,cmd+'.request');assert.ok(!existsSync(path));const tmp=path+'.tmp';writeFileSync(tmp,cmd+'\n',{flag:'wx',mode:0o600});renameSync(tmp,path);
  if(stage===7){assert.deepEqual(await awaitFile(dir,'finished.json'),{status:'finished',stages:7,earned:false});return;}
  return verifyStage(await awaitFile(dir,`stage-${stage+1}.json`),stage+1,prior);
}
// Only contributor/target payloads are exposed by the browser API. Work/list
// payloads are rendered server-side; their API is a cut-only confirmation.
function queryFor(view,id,check=false){
  assert.ok(['list','work','target','contributor'].includes(view));assert.equal(id===null,view==='list');
  const q=new URLSearchParams({view,limit:view==='work'?'1':'4'});if(id!==null)q.set('id',id);if(check)q.set('check','1');return q;
}
function verifyCut(cut,state){
  assert.ok(cut);assert.equal(cut.epoch,state.cut.epoch);assert.equal(cut.digest,state.cut.digest);
  assert.ok(Number.isSafeInteger(cut.generation)&&cut.generation>=state.cut.generation&&Date.parse(cut.expiresAt)>Date.now());
}
async function requestAPI(page,origin,q,status){
  const response=await page.request.get(origin+'/api/recognition?'+q);const body=await response.json();
  assert.equal(response.status(),status,`${q}: ${JSON.stringify(body).slice(0,200)}`);assert.match(response.headers()['cache-control'],/private, no-store/);return body;
}
export async function exactCutAPI(page,origin,state,view,id=null){
  const data=await requestAPI(page,origin,queryFor(view,id,true),200);assert.deepEqual(Object.keys(data),['cut']);verifyCut(data.cut,state);
}
export async function restrictedAPI(page,origin,view,id=null){
  assert.ok(view==='work'||view==='list');assert.deepEqual(await requestAPI(page,origin,queryFor(view,id),400),{error:'Invalid recognition query'});
}
export async function withdrawnAPI(page,origin,view,id=null){
  // Full list/work requests are intentionally invalid even during withdrawal.
  const check=view==='work'||view==='list';assert.deepEqual(await requestAPI(page,origin,queryFor(view,id,check),503),{error:'Unavailable'});
  if(check)await restrictedAPI(page,origin,view,id);
  else assert.deepEqual(await requestAPI(page,origin,queryFor(view,id,true),503),{error:'Unavailable'});
}
export async function exactRecordAPI(page,origin,state,view,id){
  assert.ok(view==='target'||view==='contributor','Only scoped full record reads are permitted');
  const data=await requestAPI(page,origin,queryFor(view,id),200);assert.equal(data.schema,'lts.recognition.public.v3');verifyCut(data.cut,state);
  const expected=state.records.filter(r=>view==='target'?r.targetId===id:r.contributors.some(c=>c.handle===id)).sort((a,b)=>a.id<b.id?-1:a.id>b.id?1:0);
  // The actual sort order may differ by view; compare a bounded complete census.
  assert.deepEqual([...data.records].sort((a,b)=>a.id<b.id?-1:a.id>b.id?1:0),expected);assert.equal(data.nextCursor,null);
}
export async function checkedSubtest(t,name,fn){
  // Node's t.test promise resolves even if the child reports a failure. Do
  // not move the DB or another browser past a failed qualification boundary.
  let ran=false,passed=false,failure;
  await t.test(name,async()=>{ran=true;try{await fn();passed=true;}catch(error){failure=error;throw error;}});
  if(!ran||!passed)throw new Error(`Stopped at failed revision browser boundary: ${name}`,{cause:failure});
}
export async function checkCatalogue(page,origin,state){
  await confirmedNavigation(page,origin,'/contributions?limit=4',catalogueSelector);
  const links=await page.locator('main ul a[href^="/contributions/"]:visible').evaluateAll(es=>es.map(e=>e.getAttribute('href')));
  // Exact record links, not category or guide navigation.
  const workLinks=links.filter(link=>link!=='/contributions/guide');assert.deepEqual(workLinks.sort(),state.records.map(r=>pathFor(r.id)).sort());
  assert.equal(await page.locator('main a[rel="next"]:visible').count(),0);await exactCutAPI(page,origin,state,'list');await restrictedAPI(page,origin,'list');
}
export async function checkDetail(page,origin,state,record,{navigate=true}={}){
  if(navigate)await confirmedNavigation(page,origin,pathFor(record.id),detailSelector);
  const actual=new URL(page.url());assert.equal(actual.origin,origin);assert.equal(actual.pathname,pathFor(record.id),'Unexpected detail navigation identity');
  // Existing browser helper verifies actual visible valuation, labels, policy,
  // current decision digests, no earned points, and mobile overflow.
  const openDecision=page.locator('main details[open] > summary').filter({hasText:'Decision references'});
  if(await openDecision.count())await openDecision.click();
  await assertVisibleDetail(page,record);
  const main=page.locator('main'),section=main.locator('section[aria-labelledby="rule-explanation"]');const v=record.valuation;
  const displayed=(await section.locator('ul > li:visible').allInnerTexts()).map(normalize);
  const expected=v.allocations.map(a=>`@${record.contributors.find(c=>c.id===a.contributorId).handle} · ${points(a.amountMinor)}`);
  assert.deepEqual(displayed,expected,'Current share list must contain exactly the current allocations');
  const labels=await section.locator('dl dt:visible').allInnerTexts(),details=await section.locator('dl dd:visible').allInnerTexts();
  assert.deepEqual(labels.map(normalize),v.explanation.map(e=>normalize(e.label)));assert.deepEqual(details.map(normalize),v.explanation.map(e=>normalize(e.detail)));
  const body=await main.innerText();for(const c of record.contributors)assert.ok(body.includes(`@${c.handle}`),'Historical attribution missing');
  const reversal='This hypothetical award was fully reversed. No current allocation remains. The original decision and its revisions are retained below.';
  if(v.band==='reversed'){assert.ok(body.includes(reversal));assert.equal(displayed.length,0);}else assert.ok(!body.includes(reversal));
  if(!await main.locator('details[open] > summary').filter({hasText:'Evidence and scope'}).count())await main.locator('summary').filter({hasText:'Evidence and scope'}).click();const evidence=main.locator('details[open]').filter({has:page.getByText('Evidence and scope',{exact:true})});
  assert.equal(await evidence.count(),1);assert.deepEqual((await evidence.locator('li:visible').allInnerTexts()).map(normalize),record.evidence.map(e=>normalize(`${e.label}. ${e.summary}`)));
  if(!record.evidence.length)assert.match(await evidence.innerText(),/No public evidence references are available/);
  assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),'Mobile horizontal overflow with history expanded');await exactCut(page,origin,state);await exactCutAPI(page,origin,state,'work',record.id);await restrictedAPI(page,origin,'work',record.id);
}
export async function checkRestored(page,origin,state,record){
  // A real history restoration may either discard the stale subtree or fetch
  // the current document anew. Both are safe; showing the previous head is not.
  await page.goBack();const visible=await visiblePublicationState(page,detailSelector);
  if(visible==='unavailable'){assert.equal(await page.locator('#rule-explanation:visible').count(),0);await checkDetail(page,origin,state,record);}
  else{assert.equal(visible,'ready');await checkDetail(page,origin,state,record,{navigate:false});}
}
