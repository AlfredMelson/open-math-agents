// Exercise the real qualification helper on synthetic, local pages. This is
// NOT an application or PostgreSQL test. Requires an existing Chromium.
import assert from 'node:assert/strict';
import { before, after, test } from 'node:test';
import { confirmedNavigation, visiblePublicationState, detailSelector, catalogueSelector } from './additions/tests/fixtures/recognition-native-browser-controls.mjs';
const { chromium } = await import(process.env.PLAYWRIGHT_MODULE ?? 'playwright');
let browser, generation=1, rollover=0;
const origin='http://127.0.0.1:8852'; // synthetic address, never accessed

const ready=`<main><div><h2 id="rule-explanation">How the rule reached this result</h2><p>27.30 Contribution Points</p></div></main>`;
const withheld=`<main><p role="status">Contribution records are temporarily unavailable.</p><div hidden><h2 id="rule-explanation">How the rule reached this result</h2><p>27.30 Contribution Points</p></div></main>`;
const delayed=`<main><p id="status" role="status">Checking publication</p><div hidden id="content"><h2 id="rule-explanation">How the rule reached this result</h2><p>27.30 Contribution Points</p></div></main><script>setTimeout(()=>{document.querySelector('#status').remove();document.querySelector('#content').hidden=false;},180)</script>`;
// Navigation and public-cut replies are explicit fixture adapters. The actual
// DOM and waitForFunction execute in Chromium, without any network request.
function htmlFor(path){
  if(path==='/delayed')return delayed;
  if(path==='/rollover'){rollover++;if(rollover===1){generation++;return withheld;}return ready;}
  if(path==='/withheld')return withheld;
  if(path==='/stalled')return delayed.split('<script>')[0];
  if(path==='/stale')return '<main><p role="status">These records have changed.</p></main>';
  if(path==='/catalogue')return '<main><p id="status" role="status">Checking publication</p><div hidden id="content"><ul><li><a href="/contributions/expanded-test">Record</a></li></ul></div></main><script>setTimeout(()=>{document.querySelector("#status").remove();document.querySelector("#content").hidden=false;},180)</script>';
  throw new Error('Unexpected fixture route '+path);
}
before(async()=>{browser=await chromium.launch(process.env.LOCAL_CHROMIUM_EXECUTABLE?{executablePath:process.env.LOCAL_CHROMIUM_EXECUTABLE}:{});});
after(async()=>{await browser?.close();});
async function withPage(t){
  const page=await browser.newPage();t.after(()=>page.close());
  return {request:{get:async url=>{
      assert.equal(url,origin+'/api/recognition?check=1&view=list&limit=1');
      return {status:()=>200,json:async()=>({cut:{epoch:1,generation,digest:'a'.repeat(64),expiresAt:'2099-01-01T00:00:00Z'}})};
    }},goto:async url=>{assert.equal(new URL(url).origin,origin);await page.setContent(htmlFor(new URL(url).pathname));return {status:()=>200};},
    waitForFunction:page.waitForFunction.bind(page),locator:page.locator.bind(page)};
}
test('delay: waits until exact visible content instead of checking placeholder',async t=>{const page=await withPage(t);await confirmedNavigation(page,origin,'/delayed',detailSelector);assert.match(await page.locator('main').innerText(),/27\.30 Contribution Points/);});
test('hidden valuation is never accepted for withheld page',async t=>{const page=await withPage(t);await page.goto(origin+'/withheld');assert.equal(await visiblePublicationState(page,detailSelector),'unavailable');assert.doesNotMatch(await page.locator('main').innerText(),/27\.30/);});
test('same-cut withheld detail fails instead of passing on hidden DOM',async t=>{const page=await withPage(t);await assert.rejects(confirmedNavigation(page,origin,'/withheld',detailSelector),/expected visible confirmed publication, got unavailable/);});
test('only observed cut rollover permits one fresh navigation',async t=>{const page=await withPage(t);await confirmedNavigation(page,origin,'/rollover',detailSelector);assert.equal(rollover,2);assert.match(await page.locator('main').innerText(),/27\.30/);});
test('stalled hydration times out instead of accepting hidden HTML',async t=>{const page=await withPage(t);await page.goto(origin+'/stalled');await assert.rejects(visiblePublicationState(page,detailSelector,350),/Timeout/);});
test('stale cursor is explicitly returned for bounded catalogue restart',async t=>{const page=await withPage(t);assert.equal(await confirmedNavigation(page,origin,'/stale',catalogueSelector,{allowStale:true}),'stale');});
test('catalogue waits for visible links before counting',async t=>{const page=await withPage(t);await confirmedNavigation(page,origin,'/catalogue',catalogueSelector);assert.equal(await page.locator('main ul a:visible').count(),1);});
