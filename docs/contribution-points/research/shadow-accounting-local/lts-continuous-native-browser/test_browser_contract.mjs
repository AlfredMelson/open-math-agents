import test from 'node:test';
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { verifyStage,verifyContinuity,points,pathFor } from './fixtures/recognition-continuous-browser-checks.mjs';
const amounts=[2000,2730,300,300,300,300,...Array(44).fill(300),300,700];
const all=amounts.map((amountMinor,i)=>({id:`fixture:${i}`,earned:false,provenance:'synthetic',status:'recognized',contributors:[{id:'github:101'}],valuation:{amountMinor,resultDigest:createHash('sha256').update(String(i)).digest('hex'),allocations:[{contributorId:'github:101',amountMinor}]}}));
function state(stage){const [count,totalMinor]=({1:[49,18830],2:[50,19130],3:[52,20130]})[stage];return{stage,recordCount:count,totalMinor,records:structuredClone(all.slice(0,count)),pendingIds:all.slice(count).map(r=>r.id),balances:{'github:101':totalMinor},earned:false,cut:{epoch:stage+1,generation:stage,digest:String(stage).repeat(64)}}}
test('all three expected stages validate',()=>{for(const n of [1,2,3])assert.deepEqual(verifyStage(state(n),n),state(n))});
test('withdrawal acknowledgement is exact',()=>{assert.equal(verifyStage({stage:4,status:'withdrawn',earned:false},4).status,'withdrawn');assert.throws(()=>verifyStage({stage:4,status:'withdrawn',earned:true},4))});
test('stage continuity preserves prior records and adds actual 3 and 10 point increments',()=>{assert.equal(verifyContinuity(state(1),state(2)).length,1);assert.deepEqual(verifyContinuity(state(2),state(3)).map(r=>r.valuation.amountMinor),[300,700])});
test('duplicate work and result identities fail',()=>{const v=state(3);v.records[1].id=v.records[0].id;assert.throws(()=>verifyStage(v,3));const w=state(3);w.records[1].valuation.resultDigest=w.records[0].valuation.resultDigest;assert.throws(()=>verifyStage(w,3))});
test('changed or missing previous records fail',()=>{const next=state(2);next.records[0].valuation.amountMinor++;assert.throws(()=>verifyContinuity(state(1),next));next.records.shift();assert.throws(()=>verifyContinuity(state(1),next))});
test('incorrect stage total or balance fails',()=>{const v=state(3);v.totalMinor++;assert.throws(()=>verifyStage(v,3));const w=state(3);w.balances['github:101']++;assert.throws(()=>verifyStage(w,3))});
test('incorrect allocation or beneficiary fails',()=>{const v=state(2);v.records[0].valuation.allocations[0].amountMinor--;assert.throws(()=>verifyStage(v,2));const w=state(2);w.records[0].valuation.allocations[0].contributorId='github:102';assert.throws(()=>verifyStage(w,2))});
test('missing pending record or unchanged epoch fails',()=>{const v=state(2);v.pendingIds.pop();assert.throws(()=>verifyStage(v,2));const w=state(2);w.cut.epoch=state(1).cut.epoch;assert.throws(()=>verifyContinuity(state(1),w))});
test('earned or non-synthetic record fails',()=>{const v=state(3);v.records[0].earned=true;assert.throws(()=>verifyStage(v,3));const w=state(3);w.records[0].provenance='retained';assert.throws(()=>verifyStage(w,3))});
test('point formatting and bounded work paths',()=>{assert.equal(points(700),'7.00');assert.equal(points(2730),'27.30');assert.equal(points(123456),'1,234.56');assert.throws(()=>points(1.5));assert.equal(pathFor('e01m:'+'a'.repeat(64)),'/contributions/e01m%3A'+'a'.repeat(64));assert.throws(()=>pathFor('../oops'))});
