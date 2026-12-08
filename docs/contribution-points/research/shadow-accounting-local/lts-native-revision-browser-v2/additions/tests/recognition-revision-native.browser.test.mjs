// Actual native browser and actual database; no mocked reader responses.
import assert from 'node:assert/strict';
import test from 'node:test';
import {awaitFile,pathFor} from './fixtures/recognition-continuous-browser-checks.mjs';
import {visiblePublicationState,detailSelector} from './fixtures/recognition-native-browser-controls.mjs';
import {verifyStage,advance,checkDetail,checkCatalogue,exactRecordAPI,checkRestored,withdrawnAPI,checkedSubtest} from './fixtures/recognition-revision-browser-checks.mjs';
const url=new URL(process.env.LTS_NATIVE_RECOGNITION_URL);assert.match(url.origin,/^http:\/\/127\.0\.0\.1:[1-9][0-9]{3,4}$/);assert.equal(url.href,url.origin+'/');const origin=url.origin;
const control=process.env.LTS_CONTINUOUS_CONTROL_DIR;assert.ok(control?.startsWith('/'));const {chromium,webkit}=await import(process.env.PLAYWRIGHT_MODULE??'playwright');
const names=['opening 10.00','successor while correction pending','decrease to 3.00','ownership transfer without amount change','restore to 10.00','reverse to 0.00'];
test('Both native browser engines observe the real correction publication sequence',async t=>{
  const sessions=[];try{
    for(const engine of [chromium,webkit]){const browser=await engine.launch(engine.name()==='chromium'?{ignoreDefaultArgs:['--disable-back-forward-cache']}:{});sessions.push({engine,browser});const page=await browser.newPage({viewport:{width:320,height:900}});sessions.at(-1).page=page;page.setDefaultTimeout(15000);await page.route('**/*',route=>{const u=new URL(route.request().url());return u.origin===origin||u.protocol==='data:'?route.continue():route.abort()});}
    let state=verifyStage(await awaitFile(control,'stage-1.json'),1);
    for(let n=1;n<=6;n++){
      const record=state.records.find(r=>r.id===state.workId);
      for(const {engine,page} of sessions)await checkedSubtest(t,`${engine.name()}: ${names[n-1]}`,async()=>{
        await page.bringToFront();if(n>1)await checkRestored(page,origin,state,record);else await checkDetail(page,origin,state,record);
        for(const row of state.records.filter(r=>r.id!==state.workId))await checkDetail(page,origin,state,row);
        for(const id of new Set(state.records.map(r=>r.targetId)))await exactRecordAPI(page,origin,state,'target',id);
        for(const id of new Set(state.records.flatMap(r=>r.contributors.map(c=>c.handle))))await exactRecordAPI(page,origin,state,'contributor',id);
        await checkDetail(page,origin,state,record);await checkCatalogue(page,origin,state); // Leave historical detail in actual browser navigation history.
      });
      const next=await advance(control,n,state);if(n<6)state=next;
    }
    const path=pathFor(state.workId);
    for(const {engine,page} of sessions)await checkedSubtest(t,`${engine.name()}: withdrawal withholds corrected history and zero head`,async()=>{
      await page.bringToFront();await page.goBack();assert.equal(new URL(page.url()).pathname,path,'Unexpected withdrawal history navigation');assert.equal(await visiblePublicationState(page,detailSelector),'unavailable');assert.equal(await page.locator('#rule-explanation:visible').count(),0);assert.doesNotMatch(await page.locator('main').innerText(),/Original hypothetical award|Exact movement|0\.00 Contribution Points/);
      assert.equal((await page.goto(origin+path)).status(),200);assert.equal(await visiblePublicationState(page,detailSelector),'unavailable');assert.equal(await page.locator('#rule-explanation:visible').count(),0);
      await withdrawnAPI(page,origin,'list');
      for(const row of state.records)await withdrawnAPI(page,origin,'work',row.id);
      for(const id of new Set(state.records.map(r=>r.targetId)))await withdrawnAPI(page,origin,'target',id);
      for(const id of new Set(state.records.flatMap(r=>r.contributors.map(c=>c.handle))))await withdrawnAPI(page,origin,'contributor',id);
      for(const p of ['/','/contributors','/a/fixture-verifier','/p/cert-fixture-proof'])assert.equal((await page.request.get(origin+p)).status(),200,p);
    });await advance(control,7,state);
  }finally{for(const {browser} of sessions)await browser.close()}
});
