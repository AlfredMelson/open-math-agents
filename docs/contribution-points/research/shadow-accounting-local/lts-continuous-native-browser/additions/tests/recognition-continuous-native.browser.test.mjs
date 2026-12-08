// Actual native browser qualification. No browser mocks, no API interception,
// no credentials or private database access from the browser.
import assert from 'node:assert/strict';
import test from 'node:test';
import { confirmedNavigation,catalogueSelector } from './fixtures/recognition-native-browser-controls.mjs';
import { awaitFile, advance, verifyStage, verifyContinuity, catalogue, detail, scopedReads, notYetPosted, staleCursor, withdrawn } from './fixtures/recognition-continuous-browser-checks.mjs';
const origin=key=>{const url=new URL(process.env[key]);assert.match(url.origin,/^http:\/\/127\.0\.0\.1:[1-9][0-9]{3,4}$/);assert.equal(url.href,url.origin+'/');return url.origin};
const enabled=origin('LTS_NATIVE_RECOGNITION_URL'),disabled=origin('LTS_NATIVE_DISABLED_URL');
const control=process.env.LTS_CONTINUOUS_CONTROL_DIR;assert.ok(control?.startsWith('/'));
const {chromium,webkit}=await import(process.env.PLAYWRIGHT_MODULE??'playwright');

test('both engines: exact native records during overlapping cuts, late settlement and withdrawal',async t=>{
  const engines=[chromium,webkit],sessions=[];
  try{
    for(const engine of engines){
      const browser=await engine.launch(engine.name()==='chromium'?{ignoreDefaultArgs:['--disable-back-forward-cache']}:{});
      const s={engine,browser,page:null,cursor:null};sessions.push(s);
      const context=await browser.newContext({viewport:{width:320,height:900}});const page=await context.newPage();s.page=page;page.setDefaultTimeout(15000);
      await page.route('**/*',route=>{const url=new URL(route.request().url());return url.origin===enabled||url.protocol==='data:'?route.continue():route.abort()});
    }
    let state=verifyStage(await awaitFile(control,'stage-1.json'),1);
    for(const s of sessions)await t.test(`${s.engine.name()} opening: 49 posted, 3 not posted`,async()=>{
      await s.page.bringToFront();await s.page.goto(enabled+'/contributions/guide');assert.match(await s.page.locator('main').innerText(),/52 work types/);
      assert.match(await s.page.locator('main').innerText(),/A06 and C02 share/);
      s.cursor=await catalogue(s.page,enabled,state);await notYetPosted(s.page,enabled,state);await scopedReads(s.page,enabled,state);
      const marginal=state.records.find(r=>r.valuation.ruleId==='e01-marginal-cumulative-v1');assert.equal(marginal.valuation.amountMinor,300);await detail(s.page,enabled,marginal,state);
      assert.equal(state.records.filter(r=>r.valuation.ruleId==='e01-marginal-cumulative-v1').length,1);
    });
    const second=await advance(control,1);const added=verifyContinuity(state,second);assert.equal(added.length,1);assert.equal(added[0].category.id,'F10');state=second;
    for(const s of sessions)await t.test(`${s.engine.name()} successor: earlier awards remain pending`,async()=>{
      await s.page.bringToFront();await staleCursor(s.page,enabled,s.cursor);s.cursor=await catalogue(s.page,enabled,state);await notYetPosted(s.page,enabled,state);await scopedReads(s.page,enabled,state);await detail(s.page,enabled,added[0],state);
    });
    const third=await advance(control,2);const late=verifyContinuity(state,third);assert.equal(late.length,2);assert.deepEqual(late.map(r=>r.valuation.amountMinor).sort((a,b)=>a-b),[300,700]);state=third;
    const marginal=state.records.find(r=>r.valuation.ruleId==='e01-marginal-cumulative-v1'&&r.valuation.amountMinor===700);assert.ok(marginal);
    assert.equal(new Set(state.records.map(r=>r.category.id)).size,50);assert.equal(state.records.filter(r=>r.valuation.ruleId==='mathematical-verified-units-v1').length,5);
    assert.equal(state.records.filter(r=>r.valuation.ruleId==='E02-matched-cpu-v1').length,1);
    assert.equal(state.records.filter(r=>r.valuation.ruleId==='e01-marginal-cumulative-v1').length,2);
    assert.equal(state.records.filter(r=>/^expansion-[a-f][0-9]{2}-v1$/.test(r.valuation.ruleId)).length,44);
    assert.ok(state.records.some(r=>r.valuation.band==='exceptional'&&r.valuation.amountMinor===2730));
    for(const s of sessions)await t.test(`${s.engine.name()} final: all 52 exact visible records and marginal shares`,async()=>{
      await s.page.bringToFront();await staleCursor(s.page,enabled,s.cursor);s.cursor=await catalogue(s.page,enabled,state);await scopedReads(s.page,enabled,state);
      for(const row of state.records)await detail(s.page,enabled,row,state);
      await s.page.goto(enabled+'/a/fixture-verifier');await s.page.locator('#contributions a[href^="/contributions/"]:visible').first().waitFor({state:'visible'});
      await detail(s.page,enabled,marginal,state);await confirmedNavigation(s.page,enabled,'/contributions',catalogueSelector);
    });
    await advance(control,3);
    for(const s of sessions)await t.test(`${s.engine.name()} withdrawal: actual history and fresh reads withheld`,async()=>{await s.page.bringToFront();await withdrawn(s.page,enabled,marginal)});
    await advance(control,4);
  }finally{for(const s of sessions)await s.browser.close()}
});
test('disabled feature: existing legacy routes remain available; recognition not exposed',async()=>{
  for(const path of ['/','/contributors','/a/fixture-verifier','/p/cert-fixture-proof']){const r=await fetch(disabled+path,{redirect:'manual'});assert.equal(r.status,200,path);assert.doesNotMatch(await r.text(),/id="contributions"|\/contributions\/guide/)}
  for(const path of ['/contributions','/contributions/guide','/api/recognition?view=contributor&id=fixture-verifier&limit=4'])assert.equal((await fetch(disabled+path,{redirect:'manual'})).status,404,path);
});
