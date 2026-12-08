import assert from 'node:assert/strict';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { measureProofPair } from '../lib/recognition/expansion/proof-shortening.mjs';
import { priorityWorld,h } from './fixtures/recognition-submission-priority-fixtures.mjs';
const metricPath=fileURLToPath(new URL('../tools/prooflen.py',import.meta.url));
const row=(label,from,chars,opts={})=>({label,from,chars,effectDigest:h('shortening:'+label),...opts});
const result=(w,items,opts)=>{const r=w.shorteningReview(items,opts);assert.equal(r.status,'complete-shortening-reference',r.reason);return r;};

test('shortening compensation follows submission order even when the strongest proof checks first',()=>{
 const w=priorityWorld({shortening:true}),a=row('first',30,800,{checkedAt:95}),b=row('second',40,600,{checkedAt:50,actorId:'github:202',channel:'site-receipt'});
 const r=result(w,[b,a]);assert.deepEqual(r.awards.map(x=>[x.actorId,x.previousBestChars,x.bestChars,x.marginalMinor]),[['github:101',1000,800,300],['github:202',800,600,700]]);assert.equal(r.totalMarginalMinor,1000);assert.equal(r.postingAuthorized,false);
});
test('splitting a single lexical improvement cannot increase the total candidate compensation',()=>{
 const w=priorityWorld({shortening:true});const one=result(w,[row('one',50,600)]);const many=result(w,[row('one1',30,950),row('one2',40,800),row('one3',50,600)]);assert.equal(one.totalMarginalMinor,1000);assert.equal(many.totalMarginalMinor,1000);assert.deepEqual(many.awards.map(x=>x.marginalMinor),[50,250,700]);
});
test('later longer result cannot receive credit by referencing an older baseline',()=>{
 const w=priorityWorld({shortening:true});const r=result(w,[row('first short',30,600),row('later long',40,800)]);assert.deepEqual(r.awards.map(a=>a.marginalMinor),[1000,0]);assert.equal(r.closingBestChars,600);
});
test('historical shortest length, not latest length, governs incremental compensation',()=>{
 const w=priorityWorld({shortening:true});const r=result(w,[row('repeat',30,800),row('record',40,390)],{bestPriorChars:600});assert.deepEqual(r.awards.map(a=>a.marginalMinor),[0,1000]);assert.equal(r.openingBestChars,600);
});
test('subthreshold reductions and the 5 percent and 20 character floor',()=>{
 const w=priorityWorld({shortening:true});const r=result(w,[row('small',30,199),row('small again',35,190),row('enough',40,180)],{anchorChars:200});assert.deepEqual(r.awards.map(a=>a.marginalMinor),[0,0,50]);
});
test('record-low replacement must preserve statement and exact artifact/verification',()=>{
 const w=priorityWorld({shortening:true});const a=row('altered',30,800,{claimDigest:h('different theorem')});assert.equal(w.shorteningReview([a]).reason,'shortening_selection_or_measurement_binding_mismatch');assert.equal(w.shorteningReview([row('a',30,800)],{measurementChange:m=>m.verificationDigest=h('wrong check')}).reason,'shortening_selection_or_measurement_binding_mismatch');
});
test('missing comparable history or practical benefit and weakened assurance hold the valuation',()=>{
 const w=priorityWorld({shortening:true}),a=row('a',30,800);assert.equal(w.shorteningReview([a],{frontierChange:f=>f.completeHistory=false}).reason,'shortening_low_water_history_incomplete');for(const field of ['assurancePreserved','practicalBenefitVerified'])assert.equal(w.shorteningReview([a],{measurementChange:m=>m[field]=false}).reason,'shortening_comparison_unresolved');
});
test('pending earlier shortening blocks later valuation instead of rewarding faster verification',()=>{
 const w=priorityWorld({shortening:true}),a=row('slow',30,800,{verification:'unresolved',relationship:'possible'}),b=row('fast',40,600);assert.equal(w.shorteningReview([a,b]).reason,'earlier_shortening_coverage_unresolved');
});
test('equal or overlapping admission intervals for different shortening effects hold',()=>{
 const w=priorityWorld({shortening:true});assert.equal(w.shorteningReview([row('a',30,800,{to:40}),row('b',40,600)]).reason,'shortening_admission_order_ambiguous');
});
test('an invalid earlier proof cannot reduce the later valid contributor award',()=>{
 const w=priorityWorld({shortening:true});const r=result(w,[row('invalid',30,800,{verification:'invalid'}),row('valid',40,600)]);assert.equal(r.totalMarginalMinor,1000);assert.equal(r.awards.length,1);
});
test('missing exceptional calibration fails closed, an approved synthetic conversion is exact',()=>{
 const a=row('very short',30,100);assert.equal(priorityWorld({shortening:true}).shorteningReview([a]).reason,'exceptional_shortening_rate_unqualified');
 const r=result(priorityWorld({shortening:true,rate:2}),[a]);assert.equal(r.totalMarginalMinor,2202);
});
test('measurement uses the actual frozen prooflen normalization on exact UTF-8 bytes',()=>{
 const a=Buffer.from('theorem sample : True := by\n  /- nested /- note -/ -/\n  exact True.intro\n'),b=Buffer.from('theorem sample:True:=by exact True.intro -- trailing comment\n');
 const m=measureProofPair(metricPath,a,b);assert.equal(m.baselineChars,m.candidateChars);assert.notEqual(m.baselineDigest,m.candidateDigest);
 const c=Buffer.from('theorem sample : True := by\n'+Array.from({length:20},(_,i)=>`  have h${i} : True := True.intro\n`).join('')+'  exact True.intro\n');
 const n=measureProofPair(metricPath,c,a);assert.ok(n.baselineChars-n.candidateChars>20);assert.equal(n.candidateDigest,m.baselineDigest);
});
