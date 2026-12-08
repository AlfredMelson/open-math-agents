import assert from 'node:assert/strict';
import { test } from 'node:test';
import { CATALOGUE, ROUTES, FROZEN, ORDINARY, BASE_REVISION } from '../lib/recognition/expansion/routes.mjs';
import { createExpansionEvaluator, scopeId, packetDigest } from '../lib/recognition/expansion/evaluator.mjs';
import { hash, sha256, sorted, canonical, factDigest } from '../lib/recognition/expansion/wire.mjs';
import { h, clone, world, domain, makePacket, review, cutFor, total, positiveRows, priorFor } from './fixtures/recognition-expansion-fixtures.mjs';

// Fictional rates, artifacts, custodians and verification receipts. None is a real award.
const w=world();
const ids=Object.keys(ROUTES);
const one=(p,options)=>review(w,[p],options).records[0];
function noAward(r,reason){
  assert.ok(r, 'missing result');assert.equal(r.valuation,null);assert.equal(r.earned,false);assert.equal(r.issuanceEnabled,false);
  assert.ok(!Object.hasOwn(r,'candidate'),'private amount leaked into the public cut result');
  if(reason)assert.ok(r.reasons.includes(reason),JSON.stringify(r.reasons));
}
function oneOf(world,p){const result=review(world,[p]);assert.equal(result.status,'complete-shadow-review');return result.records[0];}
const corrupt={
 proof:p=>p.verdictDigest=h('wrong verdict'),source:p=>p.sourceOrdinal=999,rights:p=>p.disposition='not-permitted',authorship:p=>p.originalSourceDigest=h('wrong authorship'),
 relation:p=>p.contextDigest=h('changed assumptions'),lineage:p=>p.registeredLineageDigest=h('unregistered lineage'),bound:p=>p.newNumerator=p.oldNumerator,
 method:p=>p.newMethodDigest=p.priorMethodDigest,transfer:p=>p.originOrdinal=p.useOrdinal,assembly:p=>p.components=[p.components[0]],
 negative:p=>{if(p.certificate.type==='counterexample')p.certificate.assumptionsSatisfied=false;else if(p.certificate.type==='exhaustive-search')p.certificate.examined--;else p.certificate.consequenceEvidenceDigest='unverified';},
 search:p=>p.searched=[],fidelity:p=>p.formalClaimDigest=h('different formal claim'),confirmation:p=>p.newDataDigest=p.priorDataDigest,
 repair:p=>p.beforeArtifactDigest=h('stale artifact'),reproduction:p=>p.independentRunDigests=[p.independentRunDigests[0]],assurance:p=>p.afterAssuranceDigest=h('weaker assurance'),
 release:p=>p.baselineArtifactDigest=h('old cherry-picked release'),practical:p=>p.benefitWitnessDigest='unsupported',dependency:p=>p.afterGraphDigest=p.beforeGraphDigest,
 'unique-use':p=>p.uses[1].targetDigest=p.uses[0].targetDigest,programme:p=>p.authorizedOutcome=false,cohort:p=>p.cohortDigest=h('different audience'),restricted:p=>p.accessDisposition='public-release',disposition:p=>p.status='dismissed',compensation:p=>p.disposition='already-compensated-same-effect',
};

test('all 52 exact source IDs are present, including seven unchanged delegates and 45 new routes',()=>{
  const expected=Object.entries({A:11,B:7,C:8,D:10,E:6,F:10}).flatMap(([prefix,count])=>Array.from({length:count},(_,i)=>prefix+String(i+1).padStart(2,'0')));
  assert.deepEqual(CATALOGUE.map(x=>x.id),expected);
  assert.deepEqual(Object.keys(FROZEN).sort(),['A01','A03','A04','A06','C02','C07','E02']);
  assert.equal(ids.length,45);
  for(const id of Object.keys(FROZEN))assert.equal(w.evaluator.routeStatus(id),'delegate-frozen');
  for(const id of ids)assert.equal(w.evaluator.routeStatus(id),'expansion-candidate');
  for(const id of ['A12','__proto__','constructor','toString'])assert.equal(w.evaluator.routeStatus(id),'unsupported');
});
for(const id of ids){
  test(`${id} — signed category-specific route reaches hypothetical allocation`,()=>{
    const p=makePacket(w,id),r=one(p);
    assert.equal(r.status,'hypothetical',JSON.stringify(r));assert.equal(r.category,id);assert.equal(r.valuation.amountMinor,300);
    assert.equal(r.newUnits.length,2);assert.equal(r.valuation.allocations.reduce((s,a)=>s+a.minor,0),300);
    assert.deepEqual(r.valuation.allocations.map(a=>[a.beneficiaryId,a.minor]),[['github:101',150],['github:202',150]]);
    assert.equal(r.earned,false);assert.equal(r.issuanceEnabled,false);assert.ok(!Object.hasOwn(r,'candidate'));
    assert.deepEqual(r,one(clone(p)), 'exact replay changed result');
  });
  test(`${id} — every required repository fact is necessary`,()=>{
    for(const fact of ROUTES[id].facts){
      const p=makePacket(w,id,{comparison:x=>delete x.witnessedFacts[fact]});
      noAward(one(p),'required_route_witness_missing');
    }
  });
  test(`${id} — independently signed but invalid typed evidence cannot qualify`,()=>{
    for(const entry of ROUTES[id].predicates){
      const [name]=entry.split(':');assert.ok(corrupt[name],name);
      const p=makePacket(w,id,{comparison:x=>corrupt[name](x.details[name])});
      noAward(one(p),`invalid_${name}_evidence`);
    }
  });
  test(`${id} — no independently new outcome gives zero points`,()=>{
    const r=one(makePacket(w,id,{count:0}));noAward(r);
    assert.ok(['ineligible','held','pending'].includes(r.status));
  });
}
test('all 45 new categories can coexist in one complete cut on one problem without a target cap',()=>{
  const p=ids.map(id=>makePacket(w,id)),r=review(w,p);
  assert.equal(r.status,'complete-shadow-review');assert.equal(r.records.length,45);assert.equal(total(r),13500);
  assert.equal(new Set(r.records.map(row=>row.targetId)).size,1);assert.equal(new Set(r.records.map(row=>row.workId)).size,45);
  assert.deepEqual(r,review(w,p.toReversed()));
  assert.ok(r.records.every(x=>x.earned===false&&x.issuanceEnabled===false));
});
test('all four ordinary bands and executable Exceptional arithmetic with canonical conserved shares',()=>{
  for(const [count,band,minor] of [[1,'limited',50],[2,'substantive',300],[3,'material',1000],[4,'major',2000],[5,'exceptional',2730]]){
    const r=one(makePacket(w,'A11',{count,beneficiaries:['github:3','github:1','github:2']}));
    assert.equal(r.valuation.band,band);assert.equal(r.valuation.amountMinor,minor);
    assert.equal(r.valuation.allocations.reduce((s,x)=>s+x.minor,0),minor);
    assert.equal(r.valuation.allocations.length,3);assert.equal(r.valuation.allocations[0].beneficiaryId,'github:1');
    if(count===1)assert.deepEqual(r.valuation.allocations.map(x=>x.minor),[17,17,16]);
  }
});
test('Exceptional formula has no fixed policy ceiling; missing rate or unsafe integer holds',()=>{
  const domains=[domain('A11')];
  const large=world({domains,changePolicy:p=>p.rules[0].exceptionalRateMinor=100000000});
  assert.equal(oneOf(large,makePacket(large,'A11',{count:5})).valuation.amountMinor,100002000);
  const absent=world({domains,changePolicy:p=>p.rules[0].exceptionalRateMinor=null});
  noAward(oneOf(absent,makePacket(absent,'A11',{count:5})),'exceptional_rate_missing');
  const overflow=world({domains,changePolicy:p=>p.rules[0].exceptionalRateMinor=Number.MAX_SAFE_INTEGER});
  noAward(oneOf(overflow,makePacket(overflow,'A11',{count:5})),'amount_outside_exact_range');
});
test('equivalent bundle, redundant witness and alternate accepted artifacts do not multiply a pool',()=>{
  const a=makePacket(w,'A11'),b=makePacket(w,'A11',{label:'different accepted formalization',comparison:(x,d)=>x.attained=sorted([...d.before,...d.aliases.map(a=>a.alias)])});
  const r=review(w,[a,b]);assert.equal(total(r),300);assert.deepEqual(r.records.map(x=>x.status).sort(),['duplicate','hypothetical']);assert.deepEqual(r,review(w,[b,a]));
  assert.deepEqual(review(w,[a,a]),review(w,[a]));
});
test('different subsets of one effect hold symmetrically rather than select the first or pay both',()=>{
  const a=makePacket(w,'A11',{count:1,label:'first-subset'}),b=makePacket(w,'A11',{count:2,label:'larger-subset'});
  const r=review(w,[a,b]);assert.equal(total(r),0);assert.ok(r.records.every(x=>x.status==='held'));assert.deepEqual(r,review(w,[b,a]));
});
test('distinct same-target effects can coexist; cross-route achievement alias holds both',()=>{
  const a=makePacket(w,'A11'),b=makePacket(w,'B02');assert.equal(total(review(w,[a,b])),600);
  const alias=makePacket(w,'B02',{achievementDigest:a.comparison.body.achievementDigest});
  const r=review(w,[a,alias]);assert.equal(total(r),0);assert.ok(r.records.every(x=>x.reasons.includes('semantic_overlap_unresolved')));assert.deepEqual(r,review(w,[alias,a]));
});
test('identical prior compensation becomes duplicate, changed allocations or conflicting scope stay held',()=>{
  const a=makePacket(w,'A11');const prior=[priorFor(w,a)];
  const b=makePacket(w,'A11',{label:'late alternative evidence'});
  const r=review(w,[b],{prior});assert.equal(r.records[0].status,'duplicate');noAward(r.records[0]);
  const changed=makePacket(w,'A11',{beneficiaries:['github:999']});noAward(one(changed,{prior}),'prior_compensation_overlap_or_conflict');
  const different=makePacket(w,'B02',{achievementDigest:a.comparison.body.achievementDigest});noAward(one(different,{prior}),'prior_compensation_overlap_or_conflict');
});
test('frozen-family or legacy compensation can veto a new pool through independently normalized prior coverage',()=>{
  const a=makePacket(w,'A11'),paid={...priorFor(w,a),workId:'mathematical:'+h('frozen-original')};
  noAward(one(a,{prior:[paid]}),'prior_compensation_overlap_or_conflict');
  const paid2={...paid,workId:'legacy:'+h('other-legacy'),achievementDigest:h('different-but-overlapping')};
  noAward(one(a,{prior:[paid2]}),'prior_compensation_overlap_or_conflict');
});
test('an accounting-equivalent finding without the corresponding prior coverage cannot publish',()=>{
  const a=makePacket(w,'A11',{accountingDisposition:'equivalent'});noAward(one(a),'conflicting_or_incomplete_effect_evidence');
  const prior=[priorFor(w,a)];assert.equal(one(a,{prior}).status,'duplicate');
});
test('held conflicting entitlement or amount cannot be bypassed by delivering a valid peer first',()=>{
  const a=makePacket(w,'A11'),b=makePacket(w,'A11',{beneficiaries:['github:77'],label:'conflicting entitlement'});
  const r=review(w,[a,b]);assert.equal(total(r),0);assert.deepEqual(r,review(w,[b,a]));
  const noIdentity=clone(a);noIdentity.identity=null;noIdentity.accounting=null;
  assert.equal(total(review(w,[a,noIdentity])),0);
});
test('unresolved complete-cut effects are held without blocking unrelated effects',()=>{
  const a=makePacket(w,'A11'),b=makePacket(w,'B02');const r=review(w,[a,b],{unresolvedEffects:[scopeId(w.domains.find(d=>d.category==='A11'))]});
  assert.equal(total(r),300);assert.equal(r.records.find(x=>x.category==='A11').status,'held');assert.equal(r.records.find(x=>x.category==='B02').status,'hypothetical');
});
test('missing, omitted, mismatched and unsigned cut membership never publish',()=>{
  const a=makePacket(w,'A11'),b=makePacket(w,'B02');
  assert.deepEqual(w.evaluator.reviewCompleteCut([a],null).records,[]);
  assert.equal(w.evaluator.reviewCompleteCut([a],cutFor(w,[a,b])).reason,'complete_cut_membership_mismatch');
  assert.equal(w.evaluator.reviewCompleteCut([a,b],cutFor(w,[a])).reason,'complete_cut_membership_mismatch');
  assert.equal(review(w,[a],{mutate:x=>x.complete=false}).reason,'complete_cut_binding_mismatch');
});
test('caller-provided amount, category, band or weight is rejected',()=>{
  for(const field of ['amountMinor','category','band','weights']){
    const p=makePacket(w,'A11');p[field]='operator override';noAward(one(p),'unexpected_or_missing_packet_fields');
  }
  noAward(one(makePacket(w,'A11',{comparison:x=>x.amountMinor=2000})),'semantic_comparison_binding_mismatch');
  noAward(one(makePacket(w,'A11',{identity:x=>x.weights=[9,1]})),'beneficiary_entitlement_unresolved');
});
test('stable numeric beneficiary binding, no self-selected aliases or missing ownership',()=>{
  for(const identity of [x=>x.beneficiaries=['github:001'],x=>x.beneficiaries=['github:101','github:101'],x=>x.observedActors=['github:999'],x=>x.ownership='unresolved']){
    noAward(one(makePacket(w,'A11',{identity})),'beneficiary_entitlement_unresolved');
  }
});
test('forged signature, changed bytes and independently aliased or revoked keys are denied',()=>{
  const p=makePacket(w,'A11');p.comparison.signature=p.outcome.signature;noAward(one(p),'independent_authenticated_evidence_missing');
  const q=makePacket(w,'A11');q.outcome.body.claimDigest=h('substituted claim');noAward(one(q),'independent_authenticated_evidence_missing');
  const alias=world({domains:[domain('A11')],keyAliases:{comparison:'outcome'}});noAward(oneOf(alias,makePacket(alias,'A11')),'independent_authenticated_evidence_missing');
  const expired=world({domains:[domain('A11')],grantOverrides:{outcome:{validThrough:80}}});noAward(oneOf(expired,makePacket(expired,'A11')),'independent_authenticated_evidence_missing');
  const cutAlias=world({domains:[domain('A11')],keyAliases:{cut:'outcome'}});assert.equal(review(cutAlias,[makePacket(cutAlias,'A11')]).reason,'cut_authority_not_independent');
  const revoked=world({domains:[domain('A11')],grantOverrides:{identity:{revokedAt:90}}});noAward(oneOf(revoked,makePacket(revoked,'A11')),'beneficiary_entitlement_unresolved');
});
test('policy bytes and synthetic qualification are independently pinned; overlapping or late-registered domains reject',()=>{
  assert.throws(()=>createExpansionEvaluator({...w.config,policyDigest:h('substitute')}),/pinned_configuration_digest_mismatch/);
  assert.throws(()=>world({domains:[domain('A11')],changePolicy:p=>p.mode='live'}),/invalid_shadow_policy/);
  assert.throws(()=>world({domains:[domain('A11')],changePolicy:p=>p.cohorts.holdout=p.cohorts.development}),/invalid_shadow_policy/);
  assert.throws(()=>world({domains:[domain('A11')],changePolicy:p=>p.rules[0].thresholds[1].band='limited'}),/nonmonotone/);
  const a=domain('A11'),b=domain('B02');b.units=sorted([...b.before,...a.units.filter(u=>!a.before.includes(u))]);b.aliases=[];
  assert.throws(()=>world({domains:[a,b]}),/overlapping_compensable_units/);
  const late=domain('A11');late.registeredOrdinal=21;assert.throws(()=>world({domains:[late]}),/invalid_comparison_domain/);
  const sameAnchor=domain('B02');sameAnchor.anchorDigest=a.anchorDigest;assert.throws(()=>world({domains:[a,sameAnchor]}),/duplicate_effect_anchor/);
});
test('effective window and actual event time bind late delivery; clock cannot substitute processing time',()=>{
  assert.equal(one(makePacket(w,'A11',{eventOrdinal:20})).status,'hypothetical');
  for(const eventOrdinal of [19,80,91])noAward(one(makePacket(w,'A11',{eventOrdinal})),'exact_outcome_or_effective_window_unresolved');
  noAward(one(makePacket(w,'A11',{clock:c=>c.eventOrdinal=79})),'effective_time_binding_mismatch');
});
test('frontier cannot cherry-pick baseline or count previously known or out-of-domain units',()=>{
  noAward(one(makePacket(w,'A11',{frontier:f=>f.before=[]})),'frontier_does_not_match_registered_baseline');
  noAward(one(makePacket(w,'A11',{comparison:x=>x.attained=sorted([...x.attained,h('unknown')])})),'unknown_or_regressed_comparison_units');
  noAward(one(makePacket(w,'A11',{comparison:(x,d)=>x.attained=x.attained.filter(u=>!d.before.includes(u))})),'unknown_or_regressed_comparison_units');
});
for(const id of ids.filter(id=>ROUTES[id].engine.startsWith('metric:'))){
  test(`${id} — actual measurement controls (baseline, runs, context, guardrails, claimed units)`,()=>{
    for(const mutation of [x=>x.measurements.pairs[0].baseline++,x=>x.measurements.pairs.pop(),x=>x.measurements.pairs[1].candidateRunId=x.measurements.pairs[0].candidateRunId,x=>x.measurements.pairs[0].contextDigest=h('other hardware or task'),x=>x.measurements.pairs[0].guards[0].candidate=x.measurements.pairs[0].guards[0].metric==='throughput'?0:200,x=>x.measurements.pairs[0].candidate=x.measurements.pairs[0].baseline,x=>x.attained=x.attained.slice(0,1)]){
      noAward(one(makePacket(w,id,{comparison:mutation})));
    }
  });
}
test('A07 strict numeric bound, comparable denominator and exact measured milestone gain',()=>{
  noAward(one(makePacket(w,'A07',{comparison:x=>x.details.bound.denominator++})),'invalid_bound_evidence');
  noAward(one(makePacket(w,'A07',{comparison:x=>x.details.bound.newNumerator=x.details.bound.oldNumerator+2})),'bound_gain_units_mismatch');
  const d=domain('A07');d.bound.direction='upper';const upper=world({domains:[d]});assert.equal(oneOf(upper,makePacket(upper,'A07')).valuation.amountMinor,300);
});
test('C06 complete bounded search is not an unsuccessful attempt, timeout or incomplete enumeration',()=>{
  for(const change of [c=>c.complete=false,c=>c.unknown=1,c=>c.expected=0,c=>c.examined=99,c=>c.type='timeout']){
    noAward(one(makePacket(w,'C06',{comparison:x=>change(x.details.negative.certificate)})),'invalid_negative_evidence');
  }
  const formal=makePacket(w,'C06',{comparison:(x,d)=>x.details.negative.certificate={type:'formal-impossibility',certificateDigest:x.details.negative.witnessDigest,assumptionsDigest:d.contextDigest}});assert.equal(one(formal).status,'hypothetical');
});
test('same exact prior effect remains unchanged after independent cut replay; later independent effects can advance',()=>{
  const a=makePacket(w,'A11'),b=makePacket(w,'B02'),prior=[priorFor(w,a)];const r=review(w,[a,b],{prior});assert.equal(total(r),300);assert.equal(r.records.find(x=>x.category==='A11').status,'duplicate');
});
test('malformed, non-JSON, oversize and deeply nested inputs fail closed',()=>{
  for(const p of [null,42,'string',{},[],{frontier:{}}]){const r=review(w,[p]);assert.equal(total(r),0);assert.ok(r.records.every(x=>x.valuation===null));}
  const big=makePacket(w,'A11');big.comparison.body.details.large='x'.repeat(70000);noAward(one(big),'independent_authenticated_evidence_missing');
  const deep=makePacket(w,'A11');deep.comparison.body.details.bad=Array.from({length:25}).reduce(x=>[x],0);const r=w.evaluator.reviewCompleteCut([deep],cutFor(w,[]));assert.equal(r.status,'held');assert.deepEqual(r.records,[]);
});
test('private candidate cannot be mistaken for earned or publishable valuation before accounting and complete cut',()=>{
  const p=makePacket(w,'A11');const a=w.evaluator.prepareAccounting(p);assert.equal(a.status,'private-candidate');assert.equal(a.valuation,null);assert.equal(a.earned,false);assert.equal(a.issuanceEnabled,false);
  p.accounting=null;const r=one(p);noAward(r,'conflicting_or_incomplete_effect_evidence');assert.ok(!Object.hasOwn(r,'candidate'));
});

test('cross-bound facts must agree: source date, exact fidelity source, proof polarity, invalidity witness, cohort protocol',()=>{
  const cases=[
    ['C03',x=>x.details.transfer.originOrdinal--,'invalid_transfer_evidence'],
    ['C01',x=>{x.details.source.sourceOrdinal=35;},'invalid_search_evidence'],
    ['D01',x=>x.details.fidelity.sourceDigest=h('different source artifact'),'invalid_fidelity_evidence'],
    ['A05',x=>x.details.lineage.polarity='disproof','invalid_lineage_evidence'],
    ['A08',x=>x.details.negative.certificate.witnessDigest=h('different counterexample'),'invalid_negative_evidence'],
    ['F05',x=>x.details.repair.errorWitnessDigest=h('different error'),'invalid_repair_evidence'],
    ['F04',x=>x.details.cohort.protocolDigest=h('different study protocol'),'invalid_cohort_evidence'],
    ['E06',x=>x.details['unique-use'].uses[1].outcomeDigest=x.details['unique-use'].uses[0].outcomeDigest,'invalid_unique-use_evidence'],
  ];
  for(const [id,comparison,reason] of cases)noAward(one(makePacket(w,id,{comparison})),reason);
});
test('E01 cannot introduce a weaker shortening-admission contract than the existing 20 chars and 5% gate',()=>{
  const d=domain('E01');d.metric.milestones[0].minimumAbsolute=19;
  assert.throws(()=>world({domains:[d]}),/invalid_metric_domain/);
  const e=domain('E01');e.metric.milestones[0].minimumRelativeBps=499;
  assert.throws(()=>world({domains:[e]}),/invalid_metric_domain/);
});
test('ambiguous noncanonical policy bytes reject even when the caller supplies their digest',()=>{
  const bytes=Buffer.from(JSON.stringify(w.policy,null,2));
  assert.throws(()=>createExpansionEvaluator({...w.config,policyBytes:bytes,policyDigest:sha256(bytes)}),/noncanonical_configuration_bytes/);
});

test('120 delivery permutations agree on all effect dispositions, allocations and provenance',()=>{
  const a=makePacket(w,'A11'),alias=makePacket(w,'A11',{label:'alternate evidence'}),b=makePacket(w,'B02'),c=makePacket(w,'B03'),conflict=makePacket(w,'B04',{achievementDigest:c.comparison.body.achievementDigest});
  const packets=[a,alias,b,c,conflict],expected=review(w,packets);assert.equal(total(expected),600);
  function* permutations(values){if(!values.length){yield [];return;}for(let i=0;i<values.length;i++)for(const p of permutations(values.filter((_,j)=>i!==j)))yield [values[i],...p];}
  let count=0;for(const p of permutations(packets)){assert.deepEqual(review(w,p),expected);count++;}assert.equal(count,120);
});
test('allocations conserve exact integer amounts across 1–50 beneficiaries and all five bands',()=>{
  for(const [count,amount] of [[1,50],[2,300],[3,1000],[4,2000],[5,2730]])for(let n=1;n<=50;n++){
    const beneficiaries=Array.from({length:n},(_,i)=>'github:'+(i+1)),r=one(makePacket(w,'A11',{count,beneficiaries}));
    const shares=r.valuation.allocations.map(a=>a.minor);assert.equal(shares.length,n);assert.equal(shares.reduce((s,x)=>s+x,0),amount);assert.ok(shares.every(x=>Number.isSafeInteger(x)&&x>0));assert.ok(Math.max(...shares)-Math.min(...shares)<=1);
  }
});
test('private integrity evidence pointers are not included in the public hypothetical record',()=>{
  const p=makePacket(w,'F08'),r=one(p),pointer=p.comparison.body.details.restricted.pointerDigest;
  assert.equal(r.status,'hypothetical');assert.ok(!JSON.stringify(r).includes(pointer));assert.ok(!Object.hasOwn(r,'details'));assert.ok(!Object.hasOwn(r,'witnessedFacts'));
});
test('a later policy cannot reprice an already compensated effect into a second original',()=>{
  const d=domain('A11'),old=world({domains:[d]}),p=makePacket(old,'A11'),prior=[priorFor(old,p)];
  const next=world({domains:[d],changePolicy:x=>{x.revision='fixture-expansion-0.2.0';x.rules[0].thresholds=x.rules[0].thresholds.filter(t=>t.band!=='substantive');}});
  const later=makePacket(next,'A11');const r=review(next,[later],{prior});noAward(r.records[0],'prior_compensation_overlap_or_conflict');assert.equal(total(r),0);
});
