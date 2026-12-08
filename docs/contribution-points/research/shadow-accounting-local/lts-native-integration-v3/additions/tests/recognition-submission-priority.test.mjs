import assert from 'node:assert/strict';
import test from 'node:test';
import { resolveSubmissionPriority, comparePreviouslyRecordedPriority } from '../lib/recognition/expansion/submission-priority.mjs';
import { priorityWorld,h } from './fixtures/recognition-submission-priority-fixtures.mjs';
const only=r=>{assert.equal(r.status,'complete-priority-review');assert.equal(r.decisions.length,1);return r.decisions[0];};
const permutations=a=>a.length<2?[a]:a.flatMap((x,i)=>permutations(a.filter((_,j)=>i!==j)).map(p=>[x,...p]));

test('earlier verified submission beats faster check across all ingress channels and delivery permutations',()=>{
  const w=priorityWorld({policyChange:true}),a=w.entry({label:'site',channel:'site-receipt',from:30,checkedAt:95}),
    b=w.entry({label:'pr',channel:'github-pr',actorId:'github:202',from:52,checkedAt:60}),
    c=w.entry({label:'branch',channel:'registered-branch',actorId:'github:303',from:55,checkedAt:57});
  for(const p of permutations([a,b,c])){const d=only(w.review(p));assert.equal(d.status,'priority-selected');assert.equal(d.selection.actorId,'github:101');assert.equal(d.selection.admittedFrom,30);assert.deepEqual(d.selection.verificationTimes,[95]);assert.equal(d.selection.policyDigest,w.old);assert.equal(d.postingAuthorized,false);}
});
test('verification after admission cutoff is allowed; check time cannot select a later policy',()=>{
 const w=priorityWorld({policyChange:true}),d=only(w.review([w.entry({from:49,checkedAt:99})]));assert.equal(d.selection.policyDigest,w.old);
});
test('later edited artifact has its own admission and cannot inherit an old PR timestamp',()=>{
 const w=priorityWorld({policyChange:true}),old=w.entry({label:'old',sourceId:'pr/42',from:30,verification:'invalid'}),
   edit=w.entry({label:'edited',sourceId:'pr/42',from:60,checkedAt:65}),other=w.entry({label:'other',channel:'site-receipt',actorId:'github:202',from:48,checkedAt:90});
 const d=only(w.review([edit,old,other]));assert.equal(d.selection.actorId,'github:202');assert.equal(d.selection.policyDigest,w.old);
});
test('an earlier independently invalid submission cannot reserve the award',()=>{
 const w=priorityWorld(),a=w.entry({label:'invalid',from:30,verification:'invalid'}),b=w.entry({label:'valid',actorId:'github:202',from:40});assert.equal(only(w.review([a,b])).selection.actorId,'github:202');
});
test('earlier unverified duplicate or obsolete proof holds instead of losing due to queue speed',()=>{
 const w=priorityWorld(),a=w.entry({label:'not checked',from:30,verification:'unresolved',relationship:'possible'}),b=w.entry({label:'fast',actorId:'github:202',from:40});assert.equal(only(w.review([a,b])).reason,'earlier_or_tied_submission_unresolved');
});
test('later unresolved submission does not displace a proven earlier eligible one for the same effect',()=>{
 const w=priorityWorld(),a=w.entry({label:'valid',from:30}),b=w.entry({label:'late',actorId:'github:202',from:40,verification:'unresolved',relationship:'possible'});assert.equal(only(w.review([b,a])).selection.actorId,'github:101');
});
test('clock ties and overlapping uncertainty intervals cannot select different contributors',()=>{
 const w=priorityWorld(),a=w.entry({label:'a',from:30,to:35}),b=w.entry({label:'b',from:35,to:40,actorId:'github:202'});assert.equal(only(w.review([a,b])).reason,'submission_order_ambiguous');
});
test('exact artifact and same actor aliases coalesce, but replay does not add another selection',()=>{
 const w=priorityWorld(),a=w.entry({label:'pr',from:35,artifactDigest:h('identical')}),b=w.entry({label:'receipt',channel:'site-receipt',from:30,artifactDigest:h('identical')});
 const d=only(w.review([a,b,b,a]));assert.equal(d.selection.admittedFrom,30);assert.equal(d.selection.admissionDigests.length,2);
});
test('unknown semantic scope holds the entire affected cut',()=>{
 const w=priorityWorld(),a=w.entry({label:'a'}),b=w.entry({label:'unknown',effectDigest:null,relationship:'unknown',claimant:'unresolved'});assert.equal(w.review([a,b]).reason,'unknown_semantic_scope');
});
test('exact version and verdict bytes must match',()=>{
 const w=priorityWorld(),a=w.entry({verdict:v=>v.artifactDigest=h('other proof bytes')});assert.equal(w.review([a]).reason,'unbound_admission_or_verdict');
});
test('a contributor filing a shadow receipt does not establish a live priority admission',()=>{
 const w=priorityWorld(),a=w.entry({channel:'site-receipt',live:false});assert.equal(w.review([a]).reason,'unbound_admission_or_verdict');
});
test('all configured channels must be covered, including their unresolved members',()=>{
 const w=priorityWorld(),a=w.entry();assert.equal(w.review([a],b=>b.channels.pop()).reason,'incomplete_cross_channel_admission_cut');
 const b=w.entry({label:'later',from:40});const input=w.input([a,b]);input.priorityInput.entries.pop();assert.equal(resolveSubmissionPriority(input.priorityInput,input.priorityConfig).reason,'priority_cut_membership_mismatch');
});
test('mutating a source admission or trusting the same key as the verifier fails closed',()=>{
 const w=priorityWorld(),a=w.entry();a.admission.body.admittedFrom=21;assert.equal(w.review([a]).reason,'unbound_admission_or_verdict');
 const alias=priorityWorld({aliasKeys:{verdict:'admit:github-pr'}});assert.equal(alias.review([alias.entry()]).reason,'unbound_admission_or_verdict');
});
test('different assessments for the same exact admission cannot be silently merged',()=>{
 const w=priorityWorld(),a=w.entry(),b=structuredClone(a);b.verdict=w.sign('verdict',{...a.verdict.body,status:'invalid'});b.effect=w.sign('effect',{...a.effect.body,verdictDigest:factDigest(b.verdict)});
 assert.equal(w.review([a,b]).reason,'conflicting_exact_submission_assessments');
});
import {factDigest} from '../lib/recognition/expansion/wire.mjs';
test('uncertain admission spanning a scoring revision boundary remains held',()=>{
 const w=priorityWorld({policyChange:true});assert.equal(only(w.review([w.entry({from:49,to:50})])).reason,'submission_policy_boundary_unresolved');
});
test('later discovery of an earlier eligible claim requires append-only correction, not retroactive mutation',()=>{
 const w=priorityWorld(),later=w.entry({label:'late',from:40,actorId:'github:202'}),earlier=w.entry({label:'early',from:30,checkedAt:95});
 const old=only(w.review([later])),now=only(w.review([later,earlier]));assert.equal(comparePreviouslyRecordedPriority(old,now).reason,'late_priority_evidence_requires_append_only_correction');assert.equal(comparePreviouslyRecordedPriority(old,old).status,'unchanged');
});
test('distinct verified effects on one target retain their own priority; a target is not a single award pool',()=>{
 const w=priorityWorld(),a=w.entry({label:'a',effectDigest:h('effect A')}),b=w.entry({label:'b',effectDigest:h('effect B'),actorId:'github:202'});const r=w.review([b,a]);assert.equal(r.status,'complete-priority-review');assert.equal(r.decisions.length,2);assert.ok(r.decisions.every(d=>d.status==='priority-selected'&&!d.earned));
});

test('contradictory exact verdicts and actor-based scope aliases hold, rather than select the faster verifier',()=>{
 const w=priorityWorld(),a=w.entry({label:'a',artifactDigest:h('same exact bytes'),from:30}),b=w.entry({label:'b',artifactDigest:h('same exact bytes'),actorId:'github:202',from:40,verification:'invalid'});
 assert.equal(w.review([a,b]).reason,'contradictory_exact_artifact_verification');
 const c=w.entry({label:'c',artifactDigest:h('same exact bytes'),actorId:'github:202',from:40,effectDigest:h('other purported effect')});assert.equal(w.review([a,c]).reason,'same_artifact_competing_effect_scopes');
});
