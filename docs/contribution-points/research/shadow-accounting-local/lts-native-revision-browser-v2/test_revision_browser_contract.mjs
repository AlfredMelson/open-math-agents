// Offline browser-contract data checks; no Playwright or live DOM.
import test from 'node:test';import assert from 'node:assert/strict';
import {mkdtempSync,cpSync,readFileSync,rmSync} from 'node:fs';import {tmpdir} from 'node:os';import {join,dirname} from 'node:path';import {fileURLToPath,pathToFileURL} from 'node:url';
const here=dirname(fileURLToPath(import.meta.url));const dir=mkdtempSync(join(tmpdir(),'lts-revision-browser-contract-'));
const base=process.env.LTS_BASE_BROWSER_PACKAGE;assert.ok(base);
// Exact native controls are supplied by the already verified nested V3 archive
// in the live test. The browser package's contract helper imports the same
// names. The offline test copies those from the scratch source if available.
const controls=process.env.LTS_BASE_BROWSER_CONTROLS;assert.ok(controls);
cpSync(controls,join(dir,'recognition-native-browser-controls.mjs'));
cpSync(join(base,'additions/tests/fixtures/recognition-continuous-browser-checks.mjs'),join(dir,'recognition-continuous-browser-checks.mjs'));
cpSync(join(here,'additions/tests/fixtures/recognition-revision-browser-checks.mjs'),join(dir,'recognition-revision-browser-checks.mjs'));
const {verifyStage,checkedSubtest}=await import(pathToFileURL(join(dir,'recognition-revision-browser-checks.mjs')));const data=JSON.parse(readFileSync(join(here,'testdata/stages.json'),'utf8'));
const clone=n=>structuredClone(data[n-1]);test.after(()=>rmSync(dir,{recursive:true,force:true}));
test('all six current heads and withdrawal validate in order',()=>{let prior=null;for(const s of data)prior=verifyStage(s,s.stage,prior)});
test('same amount wrong ownership is rejected',()=>{const s=clone(4);s.records[0].valuation.allocations=clone(3).records[0].valuation.allocations;assert.throws(()=>verifyStage(s,4,data[2]))});
test('zero reversal with an allocation is rejected',()=>{const s=clone(6);s.records[0].valuation.allocations=[{contributorId:'github:101',amountMinor:1}];assert.throws(()=>verifyStage(s,6,data[4]))});
test('forged history amount is rejected',()=>{const s=clone(5);s.records[0].valuation.explanation[0].detail='1.00 hypothetical points; allocations: none.';assert.throws(()=>verifyStage(s,5,data[3]))});
test('unrelated work cannot change silently',()=>{const s=clone(4);s.records[1].title='wrong';assert.throws(()=>verifyStage(s,4,data[2]))});
test('staged revision cannot change original before settlement',()=>{const s=clone(2);s.records[0].summary='early revision';assert.throws(()=>verifyStage(s,2,data[0]))});
test('stale cut epoch and digest rejected',()=>{const s=clone(3);s.cut.epoch=data[1].cut.epoch;s.cut.digest=data[1].cut.digest;assert.throws(()=>verifyStage(s,3,data[1]))});
test('earned flag, missing history or duplicate head rejected',()=>{for(const modify of [s=>s.earned=true,s=>s.records[0].evidence.pop(),s=>s.records[1]=s.records[0]]){const s=clone(6);modify(s);assert.throws(()=>verifyStage(s,6,data[4]));}});

test('failed child test stops the publication sequence before any later action',async()=>{
  const t={test:async(_name,fn)=>{try{await fn()}catch{/* Node resolves despite a failed child */}}};let advanced=false;
  await assert.rejects(async()=>{await checkedSubtest(t,'opening',async()=>{throw new Error('original failure')});advanced=true;},e=>e.message.includes('opening')&&e.cause.message==='original failure');assert.equal(advanced,false);
});
test('successful child allows transition, skipped callback does not',async()=>{
  let advanced=false;await checkedSubtest({test:async(_name,fn)=>fn()},'opening',async()=>{advanced=true});assert.equal(advanced,true);
  await assert.rejects(()=>checkedSubtest({test:async()=>{}},'missing child',async()=>assert.fail('never invoked')),/Stopped at failed/);
});
