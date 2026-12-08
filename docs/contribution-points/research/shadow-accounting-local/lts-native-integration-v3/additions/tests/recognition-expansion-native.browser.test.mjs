import assert from 'node:assert/strict';
import test from 'node:test';
import { readFileSync, writeFileSync, existsSync } from 'node:fs';
import { join } from 'node:path';
import { confirmedNavigation, visiblePublicationState, detailSelector, catalogueSelector } from './fixtures/recognition-native-browser-controls.mjs';
const origin=key=>{const url=new URL(process.env[key]);assert.match(url.origin,/^http:\/\/127\.0\.0\.1:[1-9][0-9]{3,4}$/);return url.origin;};
const enabled=origin('LTS_NATIVE_RECOGNITION_URL'),disabled=origin('LTS_NATIVE_DISABLED_URL');
const names=JSON.parse(readFileSync(new URL('../lib/recognition/expansion/public-category-names.json',import.meta.url)));
const {chromium,webkit}=await import(process.env.PLAYWRIGHT_MODULE??'playwright');
async function catalogue(page){
  for(let restart=0;restart<4;restart++){
    const links=new Set(),math=new Set(),e02=new Set();let path='/contributions?limit=20';
    let stale=false;
    for(let i=0;i<5;i++){
      const state=await confirmedNavigation(page,enabled,path,catalogueSelector,{allowStale:true});
      if(state==='stale'){stale=true;break;}
      const main=page.locator('main');
      assert.doesNotMatch(await main.innerText(),/temporarily unavailable/);
      for(const path of await main.locator('a[href^="/contributions/expanded"]:visible').evaluateAll(es=>es.map(e=>e.getAttribute('href'))))links.add(path);
      for(const path of await main.locator('a[href^="/contributions/mathematical"]:visible').evaluateAll(es=>es.map(e=>e.getAttribute('href'))))math.add(path);
      for(const path of await main.locator('a[href^="/contributions/e02"]:visible').evaluateAll(es=>es.map(e=>e.getAttribute('href'))))e02.add(path);
      const next=main.locator('a[rel="next"]:visible');if(!await next.count())break;
      path=await next.getAttribute('href');assert.ok(path?.startsWith('/contributions?')); 
    }
    if(stale)continue;
    assert.equal(links.size,45);assert.equal(math.size,5);assert.ok(e02.size>=1);return {expanded:[...links],math:[...math],e02:[...e02]};
  }
  assert.fail('Catalogue did not complete under bounded cursor restarts');
}
for(const engine of [chromium,webkit])test(`${engine.name()}: all 45 expansion records through actual native routes`,async t=>{
  const browser=await engine.launch();t.after(()=>browser.close());
  const page=await browser.newPage({viewport:{width:320,height:900}});page.setDefaultTimeout(10000);
  await page.route('**/*',route=>new URL(route.request().url()).origin===enabled||route.request().url().startsWith('data:')?route.continue():route.abort());
  await page.goto(enabled+'/contributions/guide');assert.match(await page.locator('main').innerText(),/52 work types/);
  const {expanded:paths,math,e02}=await catalogue(page);const seen=new Set();
  for(const path of paths){
    await confirmedNavigation(page,enabled,path,detailSelector);
    const body=await page.locator('main').innerText();
    assert.match(body,/Synthetic evidence/);assert.match(body,/Hypothetical valuation\s+3\.00 Contribution Points/);
    assert.match(body,/Earned Contribution Points\s+None\. No award was issued\./);
    assert.match(body,/Hypothetical shares/);assert.match(body,/fixture-verifier.*1\.50/s);assert.match(body,/fixture-prover.*1\.50/s);
    const category=body.match(/expansion-([a-f][0-9]{2})-v1/)?.[1]?.toUpperCase();assert.ok(category&&Object.hasOwn(names,category),body);
    assert.equal(await page.locator('main h1').innerText(),names[category]);seen.add(category);
    assert.match(body,/Submission priority.*Synthetic exact admission ordinal/s);
    assert.match(body,/Verification.*Synthetic independent verification ordinal/s);
    if(category==='E01')assert.match(body,/Normalized proof length.*1118 to 878 characters; 240 characters saved/s);
    assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),path);
  }
  assert.deepEqual([...seen].sort(),Object.keys(names).sort());
  // Original mathematical and efficiency families survive the mixed cut.
  let exceptional=false;
  for(const path of math){
    await confirmedNavigation(page,enabled,path,detailSelector);
    const body=await page.locator('main').innerText();assert.match(body,/mathematical-verified-units-v1/);
    assert.match(body,/Earned Contribution Points\s+None\. No award was issued\./);
    exceptional ||= /27\.30 Contribution Points · Exceptional/.test(body);
  }
  assert.ok(exceptional,'Original Exceptional fixture remains visible');
  for(const path of e02){await confirmedNavigation(page,enabled,path,detailSelector);assert.match(await page.locator('main').innerText(),/E02-matched-cpu-v1/);}
  // Scoped overlays must use the same v3 cut, not another score source.
  for(const [view,id] of [['target','fixture-interval-cover'],['contributor','fixture-verifier']]){
    const response=await page.request.get(enabled+'/api/recognition?'+new URLSearchParams({view,id,limit:'4'}));assert.equal(response.status(),200);
    const data=await response.json();assert.equal(data.schema,'lts.recognition.public.v3');assert.ok(data.records.every(r=>r.earned===false));
  }
});
test('disabled feature preserves ordinary routes',async()=>{
  for(const path of ['/','/contributors','/a/fixture-verifier','/p/cert-fixture-proof']){const r=await fetch(disabled+path);assert.equal(r.status,200,path);assert.doesNotMatch(await r.text(),/id="contributions"|\/contributions\/guide/);}
  for(const path of ['/contributions','/contributions/guide','/api/recognition?view=contributor&id=fixture-verifier&limit=4'])assert.equal((await fetch(disabled+path)).status,404,path);
});
test('withdrawal withholds expanded records and keeps legacy pages',async t=>{
  const control=process.env.LTS_NATIVE_WITHDRAWAL_CONTROL_DIR;
  assert.ok(control?.startsWith('/'),'No private runner withdrawal control');
  const request=join(control,'withdraw.request'),ack=join(control,'withdraw.sent');
  assert.ok(!existsSync(request)&&!existsSync(ack),'Withdrawal control already used');
  const browser=await chromium.launch({ignoreDefaultArgs:['--disable-back-forward-cache']});t.after(()=>browser.close());const page=await browser.newPage();
  await page.route('**/*',route=>new URL(route.request().url()).origin===enabled||route.request().url().startsWith('data:')?route.continue():route.abort());
  const {expanded}=await catalogue(page);const sample=expanded[0];assert.ok(sample);
  await confirmedNavigation(page,enabled,sample,detailSelector);
  assert.match(await page.locator('main').innerText(),/3\.00 Contribution Points/);
  await confirmedNavigation(page,enabled,'/contributions',catalogueSelector);
  const before=await fetch(enabled+'/api/recognition?view=target&id=fixture-interval-cover&limit=4');
  assert.equal(before.status,200,'Reader must be available before withdrawal');
  assert.equal((await before.json()).schema,'lts.recognition.public.v3');
  // No ps or signals in the browser sandbox. The outer runner checks that the
  // publisher belongs to this invocation and sends SIGUSR1 exactly once.
  writeFileSync(request,'withdraw\n',{flag:'wx',mode:0o600});
  for(let i=0;i<60&&!existsSync(ack);i++)await new Promise(r=>setTimeout(r,200));
  assert.equal(readFileSync(ack,'utf8'),'sent\n','Runner did not acknowledge a real signal');
  let withdrawn=false;for(let i=0;i<60;i++){const r=await fetch(enabled+'/api/recognition?view=target&id=fixture-interval-cover&limit=4');if(r.status===503){withdrawn=true;break;}await new Promise(r=>setTimeout(r,200));}assert.ok(withdrawn,'Reader never withdrew the published cut');
  await page.goBack();
  assert.equal(await visiblePublicationState(page,detailSelector),'unavailable','History restoration must settle to withheld, not merely checking');
  assert.doesNotMatch(await page.locator('main').innerText(),/3\.00 Contribution Points/);
  const fresh=await page.goto(enabled+sample);assert.equal(fresh?.status(),200);
  assert.equal(await visiblePublicationState(page,detailSelector),'unavailable','Fresh record read must be withheld');
  assert.doesNotMatch(await page.locator('main').innerText(),/3\.00 Contribution Points/);
  assert.equal((await fetch(enabled+'/p/cert-fixture-proof')).status,200);
});
