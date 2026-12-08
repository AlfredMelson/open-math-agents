import assert from 'node:assert/strict';
import { readFileSync, writeFileSync, renameSync, existsSync } from 'node:fs';
import { join } from 'node:path';
import { confirmedNavigation, visiblePublicationState, detailSelector, catalogueSelector } from './recognition-native-browser-controls.mjs';
export const stages = {1:[49,18830],2:[50,19130],3:[52,20130]};
export const actions = {1:'advance-successor',2:'settle-outstanding',3:'withdraw',4:'finish'};
const sleep=ms=>new Promise(resolve=>setTimeout(resolve,ms));
const digest=/^[a-f0-9]{64}$/u;
const workId=/^[a-z0-9][a-z0-9_.:-]{0,159}$/u;
export const pathFor=id=>{assert.match(id,workId);return '/contributions/'+encodeURIComponent(id)};
export const points=minor=>{assert.ok(Number.isSafeInteger(minor)&&minor>=0);return `${Math.floor(minor/100).toLocaleString('en-US')}.${String(minor%100).padStart(2,'0')}`};
export function verifyStage(data,stage){
  assert.equal(data.stage,stage);assert.equal(data.earned,false);
  if(stage===4){assert.deepEqual(data,{stage:4,status:'withdrawn',earned:false});return data}
  const [count,total]=stages[stage];assert.equal(data.recordCount,count);assert.equal(data.totalMinor,total);
  assert.equal(data.records.length,count);assert.equal(data.pendingIds.length,52-count);
  const all=[...data.records.map(r=>r.id),...data.pendingIds];assert.equal(new Set(all).size,52);assert.ok(all.every(id=>workId.test(id)));
  assert.ok(data.cut.epoch>0&&data.cut.generation>0&&digest.test(data.cut.digest));
  const resultDigests=new Set(),balances={};let sum=0;
  for(const record of data.records){
    assert.equal(record.earned,false);assert.equal(record.provenance,'synthetic');assert.equal(record.status,'recognized');
    const v=record.valuation;assert.ok(Number.isSafeInteger(v.amountMinor)&&v.amountMinor>0&&digest.test(v.resultDigest));
    assert.ok(!resultDigests.has(v.resultDigest));resultDigests.add(v.resultDigest);sum+=v.amountMinor;
    assert.equal(v.allocations.reduce((a,s)=>a+s.amountMinor,0),v.amountMinor);
    assert.equal(new Set(v.allocations.map(a=>a.contributorId)).size,v.allocations.length);
    assert.deepEqual(v.allocations.map(a=>a.contributorId).sort(),record.contributors.map(c=>c.id).sort());
    for(const a of v.allocations){assert.ok(Number.isSafeInteger(a.amountMinor)&&a.amountMinor>0);balances[a.contributorId]=(balances[a.contributorId]??0)+a.amountMinor}
  }
  assert.equal(sum,total);assert.deepEqual(balances,data.balances);return data;
}
export function verifyContinuity(old,next){
  assert.equal(next.stage,old.stage+1);assert.ok(next.cut.epoch>old.cut.epoch);assert.notEqual(next.cut.digest,old.cut.digest);
  const entries=new Map(next.records.map(r=>[r.id,r]));for(const row of old.records)assert.deepEqual(entries.get(row.id),row,'Previously posted record changed');
  const added=next.records.filter(r=>!old.records.some(o=>o.id===r.id));
  assert.ok(added.every(r=>old.pendingIds.includes(r.id)));
  assert.deepEqual(next.pendingIds.slice().sort(),old.pendingIds.filter(id=>!entries.has(id)).sort());
  assert.equal(added.reduce((n,r)=>n+r.valuation.amountMinor,0),next.totalMinor-old.totalMinor);
  return added;
}
export async function awaitFile(dir,name,timeout=180000){
  const target=join(dir,name),start=Date.now();while(!existsSync(target)){if(Date.now()-start>timeout)throw new Error(`Missing actual publisher acknowledgement ${name}`);await sleep(100)}
  const raw=readFileSync(target,'utf8');assert.ok(raw.length>0&&raw.length<=2*1024*1024);return JSON.parse(raw);
}
export async function advance(dir,stage){
  const command=actions[stage];assert.ok(command);const request=join(dir,command+'.request');assert.ok(!existsSync(request),'Already requested stage');
  const tmp=request+'.tmp';writeFileSync(tmp,command+'\n',{flag:'wx',mode:0o600});renameSync(tmp,request);
  if(stage===4)return assert.deepEqual(await awaitFile(dir,'finished.json'),{status:'finished',stages:4,earned:false});
  return verifyStage(await awaitFile(dir,`stage-${stage+1}.json`),stage+1);
}
export async function exactCut(page,origin,expected){
  const response=await page.request.get(origin+'/api/recognition?check=1&view=list&limit=1');assert.equal(response.status(),200);
  const {cut}=await response.json();assert.equal(cut.epoch,expected.cut.epoch);assert.equal(cut.digest,expected.cut.digest);
  assert.ok(cut.generation>=expected.cut.generation&&Date.parse(cut.expiresAt)>Date.now());return cut;
}
export async function catalogue(page,origin,expected){
  const expectedPaths=expected.records.map(r=>pathFor(r.id)).sort();
  for(let restart=0;restart<5;restart++){
    const seen=new Set();let path='/contributions?limit=20',firstCursor=null,stale=false,finished=false;
    for(let i=0;i<5;i++){
      const state=await confirmedNavigation(page,origin,path,catalogueSelector,{allowStale:true});if(state==='stale'){stale=true;break;}
      await exactCut(page,origin,expected);
      const links=await page.locator('main ul a[href^="/contributions/"]:visible').evaluateAll(es=>es.map(e=>e.getAttribute('href')));
      for(const href of links){assert.ok(expectedPaths.includes(href),'Unexpected native record '+href);assert.ok(!seen.has(href),'Duplicate paginated native record '+href);seen.add(href)}
      const next=page.locator('main a[rel="next"]:visible');if(!await next.count()){finished=true;break}
      path=await next.getAttribute('href');assert.ok(path?.startsWith('/contributions?'));firstCursor??=path;
    }
    if(stale)continue;
    assert.ok(finished,'Catalogue did not finish within bounded pages');assert.deepEqual([...seen].sort(),expectedPaths);
    assert.ok(firstCursor);return firstCursor;
  }
  assert.fail('Catalogue could not finish within bounded stale cursor restarts');
}
export async function assertVisibleDetail(page,record){
  const main=page.locator('main'),v=record.valuation,body=await main.innerText();
  assert.equal(await main.locator('#rule-explanation:visible').count(),1,'Valuation explanation is not visible');
  assert.equal(await main.locator('h1:visible').innerText(),record.title);
  assert.match(body,/Synthetic evidence/);assert.match(body,/Earned Contribution Points\s+None\. No award was issued\./);
  assert.ok(body.includes(`${points(v.amountMinor)} Contribution Points · ${v.band[0].toUpperCase()+v.band.slice(1)}`),`${record.id}: wrong visible valuation/band`);
  assert.ok(body.includes(record.category.title)&&body.includes(record.category.id),`${record.id}: wrong category`);
  assert.ok(body.includes(v.ruleId)&&body.includes(v.policyRevision),'Missing valuation binding');
  for(const a of v.allocations){const c=record.contributors.find(c=>c.id===a.contributorId);assert.ok(body.includes(`@${c.handle} · ${points(a.amountMinor)}`),'Missing exact beneficiary share')}
  for(const e of v.explanation){assert.ok(body.includes(e.label)&&body.includes(e.detail),'Missing valuation explanation: '+e.label)}
  if(v.ruleId==='e01-marginal-cumulative-v1'){
    assert.equal(v.band,'marginal');assert.match(body,/Normalized proof length/);assert.match(body,/Marginal valuation/);assert.match(body,/Submission priority/);
    assert.match(body,v.amountMinor===700?/800 to 600 characters\./:/1000 to 800 characters\./);
  }
  await main.locator('summary').filter({hasText:'Decision references'}).click();
  const references=await main.locator('details[open]').filter({has:page.getByText('Decision references',{exact:true})}).innerText();
  for(const key of ['policyDigest','evidenceDigest','resultDigest'])assert.ok(references.includes(v[key]),'Missing exact decision reference: '+key);
  assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),'Mobile horizontal overflow');
}
export async function detail(page,origin,record,expected){
  await confirmedNavigation(page,origin,pathFor(record.id),detailSelector);
  await assertVisibleDetail(page,record);await exactCut(page,origin,expected);
}
export async function scopedReads(page,origin,expected){
  for(const [view,id] of [['target','fixture-interval-cover'],['contributor','fixture-verifier'],['contributor','fixture-marginal-a'],['contributor','fixture-marginal-b']]){
    const response=await page.request.get(origin+'/api/recognition?'+new URLSearchParams({view,id,limit:'4'}));assert.equal(response.status(),200);
    assert.match(response.headers()['cache-control'],/private, no-store/);const data=await response.json();assert.equal(data.schema,'lts.recognition.public.v4');
    assert.equal(data.cut.epoch,expected.cut.epoch);assert.equal(data.cut.digest,expected.cut.digest);
    const records=expected.records.filter(r=>view==='target'?r.targetId===id:r.contributors.some(c=>c.handle===id)).sort((a,b)=>a.id<b.id?-1:a.id>b.id?1:0).slice(0,4);
    assert.deepEqual(data.records,records);assert.ok(data.records.every(r=>r.earned===false));
    assert.ok(data.marginalPolicies.some(p=>p.revision==='fixture-e01-marginal-v1'));
  }
}
export async function notYetPosted(page,origin,expected){
  for(const id of expected.pendingIds){const res=await page.request.get(origin+'/api/recognition?'+new URLSearchParams({check:'1',view:'work',id,limit:'1'}));assert.equal(res.status(),404,`Unposted record must not be readable: ${id}`)}
}
export async function staleCursor(page,origin,cursor){
  assert.ok(cursor);assert.equal(await confirmedNavigation(page,origin,cursor,catalogueSelector,{allowStale:true}),'stale','Prior-cut cursor must not return a new-cut page');
}
export async function withdrawn(page,origin,record){
  await page.goBack();assert.equal(await visiblePublicationState(page,detailSelector),'unavailable','History restoration must settle to withheld');
  assert.equal(await page.locator('#rule-explanation:visible').count(),0);assert.doesNotMatch(await page.locator('main').innerText(),/7\.00 Contribution Points/);
  const res=await page.goto(origin+pathFor(record.id));assert.equal(res.status(),200);assert.equal(await visiblePublicationState(page,detailSelector),'unavailable');
  assert.doesNotMatch(await page.locator('main').innerText(),/7\.00 Contribution Points/);
  assert.equal((await page.request.get(origin+'/api/recognition?view=contributor&id=fixture-verifier&limit=4')).status(),503);
  for(const path of ['/','/contributors','/a/fixture-verifier','/p/cert-fixture-proof'])assert.equal((await page.request.get(origin+path)).status(),200,path);
}
