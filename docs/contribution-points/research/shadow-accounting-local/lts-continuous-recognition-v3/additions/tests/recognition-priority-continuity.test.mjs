import assert from 'node:assert/strict';
import test from 'node:test';
import { factDigest } from '../lib/recognition/expansion/wire.mjs';
import { resolveSubmissionPriority } from '../lib/recognition/expansion/submission-priority.mjs';
import { verifyPriorityContinuation as continuation } from '../lib/recognition/expansion/priority-continuity.mjs';
import { priorityWorld,h } from './fixtures/recognition-submission-priority-fixtures.mjs';
const ready='verified-priority-continuation';
function wrap(w,entries,through){
  const x=w.input(entries,b=>{b.through=through;b.channels=b.channels.map(c=>({...c,through}));});
  return {input:x.priorityInput,config:x.priorityConfig};
}
function setup(){
  const w=priorityWorld({through:45,policyChange:true});
  const a={label:'early exact candidate',from:30,actorId:'github:101',channel:'github-pr'};
  const b={label:'late exact candidate',from:35,actorId:'github:202',channel:'site-receipt',checkedAt:36};
  const unresolved=w.entry({...a,verification:'unresolved'}), checked=w.entry({...a,checkedAt:75}), later=w.entry(b);
  return {w,a,b,unresolved,checked,later,old:wrap(w,[unresolved,later],45),next:wrap(w,[checked,later],80)};
}
const opts=p=>({expectedPreviousCutDigest:factDigest(p.input.cut)});
const compare=(p,n,more={})=>continuation(p,n,{...opts(p),...more});
test('earlier admission held in old cut wins after late verification in next cut',()=>{
  const x=setup(),old=resolveSubmissionPriority(x.old.input,x.old.config);assert.equal(old.decisions[0].status,'held');
  const r=compare(x.old,x.next);assert.equal(r.status,ready);assert.equal(r.body.decisions[0].selection.actorId,'github:101');
  assert.equal(r.body.decisions[0].selection.admittedFrom,30);assert.equal(r.body.decisions[0].selection.policyDigest,x.w.old);assert.equal(r.earned,false);
});
test('omitted unresolved earlier admission cannot turn faster checker into a winner',()=>{const x=setup();assert.equal(compare(x.old,wrap(x.w,[x.later],80)).reason,'continuity_prior_admission_omitted');});
test('no post-seal backdated admission can silently enter a complete prior cut',()=>{const x=setup();const back=x.w.entry({label:'backdated',from:32,actorId:'github:333',checkedAt:77});assert.equal(compare(x.old,wrap(x.w,[x.checked,x.later,back],80)).reason,'continuity_backdated_or_omitted_admission');});
test('later admitted distinct effect receives its own prospective policy',()=>{const x=setup();const c=x.w.entry({label:'new after policy boundary',from:65,effectDigest:h('new effect'),checkedAt:72});const r=compare(x.old,wrap(x.w,[x.checked,x.later,c],80));assert.equal(r.status,ready);assert.equal(r.body.decisions.find(y=>y.effectDigest===h('new effect')).selection.policyDigest,x.w.next);});
test('a definitive old verdict cannot be replaced by a conflicting verdict',()=>{const x=setup();const invalid=x.w.entry({...x.b,verification:'invalid'});assert.equal(compare(x.old,wrap(x.w,[x.checked,invalid],80)).reason,'continuity_final_verdict_changed');});
test('established semantic scope cannot be moved to another award in a later cut',()=>{const x=setup();const changed=x.w.entry({...x.a,checkedAt:75,effectDigest:h('different effect')});assert.equal(compare(x.old,wrap(x.w,[changed,x.later],80)).reason,'continuity_established_effect_changed');});
test('wrong retained prior cut digest holds',()=>{const x=setup();assert.equal(compare(x.old,x.next,{expectedPreviousCutDigest:'f'.repeat(64)}).reason,'continuity_cut_unverified');});
test('equal or regressing admission frontier holds',()=>{const x=setup();assert.equal(compare(x.old,wrap(x.w,[x.checked,x.later],45)).reason,'continuity_frontier_regressed_or_changed');});
test('reordered exact observations have the same continuation commitment',()=>{const x=setup();const a=compare(x.old,x.next),b=compare(x.old,wrap(x.w,[x.later,x.checked],80));assert.deepEqual(a,b);});
test('a previously booked winning effect remains attributed to the same submission',()=>{const x=setup(),old=wrap(x.w,[x.checked,x.later],45),prior=resolveSubmissionPriority(old.input,old.config).decisions[0];const r=compare(old,x.next,{booked:[prior]});assert.equal(r.status,ready);assert.deepEqual(r.body.booked,[prior.effectDigest]);});
test('a booked census with an incompatible beneficiary cannot be silently rewritten',()=>{const x=setup(),old=wrap(x.w,[x.checked,x.later],45),prior=resolveSubmissionPriority(old.input,old.config).decisions[0];assert.equal(compare(old,x.next,{booked:[{...prior,selection:{...prior.selection,actorId:'github:999'}}]}).reason,'continuity_booked_priority_conflict');});
test('later invalid first submission allows next valid admission without check-time credit',()=>{const x=setup(),bad=x.w.entry({...x.a,verification:'invalid',checkedAt:76}),r=compare(x.old,wrap(x.w,[bad,x.later],80));assert.equal(r.status,ready);assert.equal(r.body.decisions[0].selection.actorId,'github:202');assert.equal(r.body.decisions[0].selection.admittedFrom,35);});
