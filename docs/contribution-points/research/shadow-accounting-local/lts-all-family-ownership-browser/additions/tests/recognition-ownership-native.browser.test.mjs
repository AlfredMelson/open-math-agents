// Real isolated site and real PostgreSQL-certified read, no mocked API.
import assert from 'node:assert/strict';
import test from 'node:test';
import {existsSync,writeFileSync,renameSync,readFileSync} from 'node:fs';
import {join} from 'node:path';
import {confirmedNavigation,visiblePublicationState,detailSelector,catalogueSelector} from './fixtures/recognition-native-browser-controls.mjs';
import {checkedSubtest} from './fixtures/recognition-revision-browser-checks.mjs';
import {workPath,handle,points,normalize,selected,query,verifyCut,verifyState,verifyScoped} from './fixtures/recognition-ownership-browser-state.mjs';
const url=new URL(process.env.LTS_NATIVE_RECOGNITION_URL);assert.match(url.origin,/^http:\/\/127\.0\.0\.1:[1-9][0-9]{3,4}$/);assert.equal(url.href,url.origin+'/');const origin=url.origin;
const control=process.env.LTS_CONTINUOUS_CONTROL_DIR;assert.ok(control?.startsWith('/'));const {chromium,webkit}=await import(process.env.PLAYWRIGHT_MODULE??'playwright');
const delay=ms=>new Promise(r=>setTimeout(r,ms));
async function awaitFile(name,ms=600000){const end=Date.now()+ms;while(Date.now()<end){if(existsSync(join(control,'failed.json')))assert.fail('Actual ownership PostgreSQL service failed; inspect ownership-browser-service.log');if(existsSync(join(control,name)))return JSON.parse(readFileSync(join(control,name),'utf8'));await delay(100);}assert.fail('Missing actual ownership stage: '+name);}
function command(name){assert.ok(['withdraw','finish'].includes(name));const p=join(control,name+'.request'),tmp=p+'.tmp';assert.ok(!existsSync(p));writeFileSync(tmp,name+'\n',{flag:'wx',mode:0o600});renameSync(tmp,p);}
async function api(page,q,code){const res=await page.request.get(origin+'/api/recognition?'+q);const data=await res.json();assert.equal(res.status(),code,`${q}: ${JSON.stringify(data).slice(0,200)}`);assert.match(res.headers()['cache-control'],/private, no-store/);return data;}
async function exactCut(page,state,view='list',selector=null){const data=await api(page,query(view,selector,{check:true}),200);assert.deepEqual(Object.keys(data),['cut']);verifyCut(data.cut,state.cut);}
async function catalogue(page,state,view='list',selector=null,status=null){
 const expected=selected(state,view,selector,status),q=query(view,selector,{limit:20});if(status)q.set('status',status);
 let path='/contributions?'+q;const found=[];let pages=0;
 while(path){assert.ok(++pages<=4,'Unbounded catalogue pagination');const expectedPage=expected.slice(found.length,found.length+20);
  if(expectedPage.length)await confirmedNavigation(page,origin,path,catalogueSelector);
  else{assert.equal((await page.goto(origin+path)).status(),200);await page.getByText('No public records match this view.',{exact:true}).waitFor({state:'visible',timeout:10000});}
  const rows=await page.locator('main ul li:visible').evaluateAll(elements=>elements.flatMap(li=>{const a=li.querySelector('a[href^="/contributions/"]');return a?[{href:a.getAttribute('href'),title:a.innerText,owners:[...li.querySelectorAll('p a[href^="/a/"]')].map(e=>e.innerText),text:li.innerText}]:[]}));
  assert.deepEqual(rows.map(r=>r.href),expectedPage.map(r=>workPath(r.id)));assert.deepEqual(rows.map(r=>normalize(r.title)),expectedPage.map(r=>normalize(r.title)));
  for(let i=0;i<rows.length;i++){assert.deepEqual(rows[i].owners,expectedPage[i].contributors.map(p=>'@'+p.handle));assert.ok(rows[i].text.includes(expectedPage[i].status==='corrected'?'Correction recorded':'Recognized'));}
  found.push(...rows.map(r=>r.href));await exactCut(page,state,view,selector);
  const next=page.locator('main a[rel="next"]:visible');if(await next.count()){path=await next.getAttribute('href');assert.ok(path?.startsWith('/contributions?'));}else path=null;
 }
 assert.deepEqual(found,expected.map(r=>workPath(r.id)));assert.equal(new Set(found).size,found.length);
}
async function detail(page,state,r){
 await confirmedNavigation(page,origin,workPath(r.id),detailSelector);assert.equal(new URL(page.url()).pathname,workPath(r.id));const main=page.locator('main'),v=r.valuation,section=main.locator('section[aria-labelledby="rule-explanation"]');
 assert.equal(await main.locator('#rule-explanation:visible').count(),1);assert.equal(await section.count(),1);assert.equal(await main.locator('h1:visible').innerText(),r.title);const body=normalize(await main.innerText());assert.match(body,/Synthetic evidence/);assert.match(body,/Earned Contribution Points None\. No award was issued\./);assert.ok(body.includes(`${points(v.amountMinor)} Contribution Points · ${v.band[0].toUpperCase()+v.band.slice(1)}`));assert.ok(body.includes(r.category.title)&&body.includes(r.category.id));assert.ok(body.includes(v.ruleId)&&body.includes(v.policyRevision));
 assert.deepEqual((await main.locator('dl').first().locator('a[href^="/a/"]:visible').allInnerTexts()).map(normalize),r.contributors.map(p=>'@'+p.handle),'Current attribution contains former or missing owner');
 const shareList=(await section.locator('ul > li:visible').allInnerTexts()).map(normalize);assert.deepEqual(shareList,v.allocations.map(a=>`@${r.contributors.find(p=>p.id===a.contributorId).handle} · ${points(a.amountMinor)}`));
 assert.deepEqual((await section.locator('dl dt:visible').allInnerTexts()).map(normalize),v.explanation.map(e=>e.label));assert.deepEqual((await section.locator('dl dd:visible').allInnerTexts()).map(normalize),v.explanation.map(e=>normalize(e.detail)));
 await main.locator('summary').filter({hasText:'Decision references'}).click();const ref=main.locator('details[open]').filter({has:page.getByText('Decision references',{exact:true})});const refs=await ref.innerText();for(const key of ['policyDigest','evidenceDigest','resultDigest'])assert.ok(refs.includes(v[key]));
 await main.locator('summary').filter({hasText:'Evidence and scope'}).click();const evidence=main.locator('details[open]').filter({has:page.getByText('Evidence and scope',{exact:true})});assert.deepEqual((await evidence.locator('li:visible').allInnerTexts()).map(normalize),r.evidence.map(e=>normalize(`${e.label}. ${e.summary}`)));assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),'Mobile horizontal overflow with history expanded');await exactCut(page,state,'work',r.id);
}
async function scoped(page,state,view,id){verifyScoped(await api(page,query(view,id),200),state,view,id);}
async function rejected(page,view,id=null){assert.deepEqual(await api(page,query(view,id),400),{error:'Invalid recognition query'});}
async function unavailable(page,view,id=null){const check=view==='work'||view==='list';assert.deepEqual(await api(page,query(view,id,{check}),503),{error:'Unavailable'});if(check)await rejected(page,view,id);else assert.deepEqual(await api(page,query(view,id,{check:true}),503),{error:'Unavailable'});}

test('Actual native browsers render and withdraw all four certified ownership corrections',async t=>{
 const sessions=[];try{
  // Start engines before the certificate is issued to preserve its fixed lifetime.
  for(const engine of [chromium,webkit]){const browser=await engine.launch(engine.name()==='chromium'?{ignoreDefaultArgs:['--disable-back-forward-cache']}:{});sessions.push({engine,browser});const page=await browser.newPage({viewport:{width:320,height:900}});sessions.at(-1).page=page;page.setDefaultTimeout(15000);await page.route('**/*',route=>{const u=new URL(route.request().url());return u.origin===origin||u.protocol==='data:'?route.continue():route.abort()});}
  const state=verifyState(await awaitFile('stage-1.json'));const corrections=selected(state,'list',null,'corrected');const actors=[...new Set([...state.formerActors,...state.currentActors])].sort();const targets=[...new Set(corrections.map(r=>r.targetId))].sort();
  for(const {engine,page} of sessions){await page.bringToFront();
   await checkedSubtest(t,`${engine.name()}: all 52 catalogue records and four corrected records`,async()=>{await catalogue(page,state);await catalogue(page,state,'list',null,'corrected');});
   await checkedSubtest(t,`${engine.name()}: current-only attribution and exact original/corrected histories`,async()=>{for(const r of corrections)await detail(page,state,r);const sample=state.records.find(r=>r.status==='recognized'&&r.contributors.some(p=>state.formerActors.includes(p.id)));assert.ok(sample,'No unrelated retained former-owner credit fixture');await detail(page,state,sample);});
   await checkedSubtest(t,`${engine.name()}: exact current-owner and former-owner catalogue indexes`,async()=>{for(const a of actors){await catalogue(page,state,'contributor',handle(a));await scoped(page,state,'contributor',handle(a));}});
   await checkedSubtest(t,`${engine.name()}: target scopes and restricted work/catalogue APIs`,async()=>{for(const target of targets)await scoped(page,state,'target',target);await rejected(page,'list');for(const r of corrections)await rejected(page,'work',r.id);await detail(page,state,corrections[0]);await catalogue(page,state,'list',null,'corrected');});
  }
  command('withdraw');assert.deepEqual(await awaitFile('stage-2.json',120000),{stage:2,status:'withdrawn',earned:false});
  for(const {engine,page} of sessions)await checkedSubtest(t,`${engine.name()}: withdrawal withholds corrected history and preserves legacy routes`,async()=>{
   await page.bringToFront();await page.goBack();assert.equal(new URL(page.url()).pathname,workPath(corrections[0].id));assert.equal(await visiblePublicationState(page,detailSelector),'unavailable');assert.equal(await page.locator('#rule-explanation:visible').count(),0);assert.doesNotMatch(await page.locator('main').innerText(),/Original ownership allocation|Corrected ownership allocation|Exact movement/);
   for(const r of corrections){assert.equal((await page.goto(origin+workPath(r.id))).status(),200);assert.equal(await visiblePublicationState(page,detailSelector),'unavailable');assert.equal(await page.locator('#rule-explanation:visible').count(),0);await unavailable(page,'work',r.id);}
   await unavailable(page,'list');for(const a of actors)await unavailable(page,'contributor',handle(a));for(const target of targets)await unavailable(page,'target',target);
   for(const path of ['/','/contributors','/a/fixture-verifier','/p/cert-fixture-proof'])assert.equal((await page.request.get(origin+path)).status(),200,path);
  });
  command('finish');assert.deepEqual(await awaitFile('finished.json',120000),{status:'finished',stages:2,earned:false});
 }finally{for(const {browser} of sessions)await browser.close()}
});
