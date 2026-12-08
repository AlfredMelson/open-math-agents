import { ROUTES, FROZEN, ORDINARY, BASE_REVISION } from './routes.mjs';
import { validatePredicates } from './predicates.mjs';
import { sha256, digest, positive, nonnegative, shape, sortedUnique, sorted, subset, same, canonical, hash, factDigest, trusted, independent, github } from './wire.mjs';

// This module cannot issue points or write to any ledger. It accepts only explicitly fictional
// shadow policies. Never connect these receipts to the frozen production-intended writer.
export const PURPOSE='expanded-recognition-shadow';
const schema='lts.expansion.policy.v1', registrySchema='lts.expansion.registry.v1';
const kinds=Object.freeze({approval:'expansion-calibration',frontier:'expansion-frontier',outcome:'expansion-outcome',clock:'expansion-clock',comparison:'expansion-comparison',identity:'expansion-identity',accounting:'expansion-accounting',cut:'expansion-complete-cut'});
export const RECEIPT_KINDS=kinds;
const target=x=>typeof x==='string'&&/^[A-Za-z0-9][A-Za-z0-9_.:'-]{0,159}$/.test(x);
const work=x=>typeof x==='string'&&/^expanded:[a-f0-9]{64}$/.test(x);
// An independently normalized prior cut may contain legacy and frozen-family effects.
const priorWorkId=x=>typeof x==='string'&&/^[a-z][a-z0-9_-]{0,31}:[a-f0-9]{64}$/.test(x);
const ord=(a,b)=>a<b?-1:a>b?1:0;
const allDigests=a=>Array.isArray(a)&&a.every(digest);
const unique=a=>new Set(a).size===a.length;
const range=(n,min,max)=>Number.isSafeInteger(n)&&n>=min&&n<=max;
const pending=(reason,extra={})=>({status:'pending',reasons:[reason],earned:false,issuanceEnabled:false,valuation:null,...extra});
const held=(reason,extra={})=>({...pending(reason,extra),status:'held'});
const domainFields=['category','anchorDigest','targetId','contextDigest','referenceDigest','baselineArtifactDigest','accountingScopeDigest','registeredOrdinal','units','before','aliases','programmeDigest','metric','bound'];
const requiredGuards={E01:['checker_cpu','peak_memory'],E03:['checker_cpu','throughput'],E04:['checker_cpu','peak_memory','failed_tasks'],E05:['checker_cpu','peak_memory'],F04:['incorrect_tasks'],F07:['throughput','tail_latency','failed_tasks'],F09:['incorrect_tasks']};
const guardDirection={checker_cpu:'down',peak_memory:'down',throughput:'up',tail_latency:'down',failed_tasks:'down',incorrect_tasks:'down'};
const validSeries=(a,n)=>Array.isArray(a)&&a.length===n&&a.every(nonnegative);
export const scopeId=d=>'expanded:'+hash(['lts.expansion.effect.v1',d.anchorDigest]);
export const domainDigest=d=>hash(['lts.expansion.domain.v1',d]);
export const packetDigest=p=>hash(['lts.expansion.packet.v1',p],512*1024);

function readBytes(bytes,expected,limit){
  if(!Buffer.isBuffer(bytes)||bytes.length>limit||!digest(expected)||sha256(bytes)!==expected)throw new TypeError('pinned_configuration_digest_mismatch');
  const text=new TextDecoder('utf-8',{fatal:true}).decode(bytes);
  const parsed=JSON.parse(text);
  if(canonical(parsed,limit)!==text)throw new TypeError('noncanonical_configuration_bytes');
  return parsed;
}
function validMilestones(rows,potential,relative){
  if(!Array.isArray(rows)||rows.length!==potential.length||!rows.length)return false;
  if(!rows.every((r,i)=>shape(r,relative?['unit','minimumAbsolute','minimumRelativeBps']:['unit','minimumAbsolute'])&&digest(r.unit)&&positive(r.minimumAbsolute)&&(!i||r.minimumAbsolute>rows[i-1].minimumAbsolute)&&
      (!relative||(range(r.minimumRelativeBps,0,1000000)&&(!i||r.minimumRelativeBps>=rows[i-1].minimumRelativeBps)))))return false;
  return same(sorted(rows.map(r=>r.unit)),potential)&&unique(rows.map(r=>r.unit));
}
function validateMetric(m,s,potential){
  const [,metric,direction]=s.engine.split(':');
  if(!shape(m,['metric','direction','protocolDigest','pairIds','baselineRunIds','baseline','milestones','guardrails'])||m.metric!==metric||m.direction!==direction||!digest(m.protocolDigest)||
     !sortedUnique(m.pairIds,digest,9)||m.pairIds.length<3||!allDigests(m.baselineRunIds)||m.baselineRunIds.length!==m.pairIds.length||!unique(m.baselineRunIds)||!validSeries(m.baseline,m.pairIds.length)||
     !validMilestones(m.milestones,potential,true)||!Array.isArray(m.guardrails))return false;
  if(direction==='down'&&(!m.baseline.every(positive)||!m.milestones.every(x=>x.minimumRelativeBps>0)))return false;
  // Preserve the frozen repository's minimum accepted-shortening boundary, not a new award rate.
  if(s.id==='E01'&&m.milestones.some(x=>x.minimumAbsolute<20||x.minimumRelativeBps<500))return false;
  if(m.baseline.some(x=>x===0)&&m.milestones.some(x=>x.minimumRelativeBps>0))return false;
  if(m.guardrails.length!==(requiredGuards[s.id]??[]).length||!same(sorted(m.guardrails.map(x=>x.metric)),sorted(requiredGuards[s.id]??[])))return false;
  return m.guardrails.every(g=>shape(g,['metric','direction','baseline','maxRegressionBps'])&&g.direction===guardDirection[g.metric]&&validSeries(g.baseline,m.pairIds.length)&&range(g.maxRegressionBps,0,10000));
}
function validateBound(b,potential){return shape(b,['direction','oldNumerator','denominator','unitDigest','milestones'])&&['lower','upper'].includes(b.direction)&&Number.isSafeInteger(b.oldNumerator)&&positive(b.denominator)&&digest(b.unitDigest)&&validMilestones(b.milestones,potential,false);}
function readRegistry(registry,policy){
  if(!shape(registry,['schema','domains'])||registry.schema!==registrySchema||!Array.isArray(registry.domains)||!registry.domains.length||registry.domains.length>128)throw new TypeError('invalid_registry');
  const domains=new Map(), anchors=new Set(), reserved=new Set(), known=new Set(), aliasKeys=new Set(), canonKeys=new Set();
  for(const d of registry.domains){
    const spec=Object.hasOwn(ROUTES,d?.category)?ROUTES[d.category]:null;
    if(!shape(d,domainFields)||!spec||![d.anchorDigest,d.contextDigest,d.referenceDigest,d.baselineArtifactDigest,d.accountingScopeDigest].every(digest)||!target(d.targetId)||!positive(d.registeredOrdinal)||d.registeredOrdinal>=policy.effectiveFrom||
       !sortedUnique(d.units,digest,64)||!d.units.length||!sortedUnique(d.before,digest,64)||!subset(d.before,d.units)||d.before.length===d.units.length||!Array.isArray(d.aliases)||d.aliases.length>64||
       (spec.predicates.includes('programme')?!digest(d.programmeDigest):d.programmeDigest!==null))throw new TypeError('invalid_comparison_domain');
    const potential=d.units.filter(u=>!d.before.includes(u));
    if(anchors.has(d.anchorDigest))throw new TypeError('duplicate_effect_anchor');anchors.add(d.anchorDigest);
    for(const u of d.units)canonKeys.add(u);
    for(const u of d.before)known.add(u);
    for(const u of potential){if(reserved.has(u))throw new TypeError('overlapping_compensable_units');reserved.add(u);}
    for(const a of d.aliases){
      if(!shape(a,['alias','units'])||!digest(a.alias)||d.units.includes(a.alias)||aliasKeys.has(a.alias)||!sortedUnique(a.units,digest,64)||!a.units.length||!subset(a.units,d.units))throw new TypeError('invalid_or_ambiguous_alias');
      aliasKeys.add(a.alias);
    }
    if(spec.engine.startsWith('metric:')){if(!validateMetric(d.metric,spec,potential)||d.bound!==null)throw new TypeError('invalid_metric_domain');}
    else if(spec.engine==='bound'){if(!validateBound(d.bound,potential)||d.metric!==null)throw new TypeError('invalid_bound_domain');}
    else if(d.metric!==null||d.bound!==null)throw new TypeError('unexpected_measurement_contract');
    domains.set(domainDigest(d),d);
  }
  for(const u of reserved)if(known.has(u))throw new TypeError('previously_known_unit_reserved_as_new');
  for(const a of aliasKeys)if(canonKeys.has(a))throw new TypeError('alias_collides_with_canonical_unit');
  return domains;
}
function readRules(p){
  if(!shape(p,['schema','mode','baseRevision','revision','registryDigest','clockDomainDigest','effectiveFrom','effectiveBefore','cohorts','rules'])||p.schema!==schema||p.mode!=='synthetic-shadow-only'||p.baseRevision!==BASE_REVISION||typeof p.revision!=='string'||!/^[a-z0-9][a-z0-9.-]{0,79}$/.test(p.revision)||!digest(p.registryDigest)||!digest(p.clockDomainDigest)||!positive(p.effectiveFrom)||!positive(p.effectiveBefore)||p.effectiveFrom>=p.effectiveBefore||
     !shape(p.cohorts,['development','calibration','holdout','adversarial'])||!Object.values(p.cohorts).every(digest)||!unique(Object.values(p.cohorts))||!Array.isArray(p.rules)||!p.rules.length||p.rules.length>45)throw new TypeError('invalid_shadow_policy');
  const rules=new Map();
  for(const r of p.rules){
    if(!shape(r,['category','thresholds','exceptionalFrom','exceptionalRateMinor'])||!Object.hasOwn(ROUTES,r.category)||rules.has(r.category)||!Array.isArray(r.thresholds)||!r.thresholds.length||r.thresholds.length>4||!range(r.exceptionalFrom,2,65)||!(r.exceptionalRateMinor===null||positive(r.exceptionalRateMinor)))throw new TypeError('invalid_rate_rule');
    let lastMin=0,lastAmount=0;
    for(const t of r.thresholds){if(!shape(t,['minimumUnits','band'])||!range(t.minimumUnits,1,64)||t.minimumUnits<=lastMin||t.minimumUnits>=r.exceptionalFrom||!Object.hasOwn(ORDINARY,t.band)||ORDINARY[t.band]<=lastAmount)throw new TypeError('nonmonotone_rate_rule');lastMin=t.minimumUnits;lastAmount=ORDINARY[t.band];}
    rules.set(r.category,r);
  }
  return rules;
}
function normalize(raw,d){
  if(!sortedUnique(raw,digest,64))return null;
  const set=new Set(), aliases=new Map(d.aliases.map(a=>[a.alias,a.units]));
  for(const u of raw){if(d.units.includes(u))set.add(u);else if(aliases.has(u))for(const x of aliases.get(u))set.add(x);else return null;}
  return [...set].sort();
}
function metricUnits(measure,d,o){
  const m=d.metric,n=m.pairIds.length;
  if(!shape(measure,['protocolDigest','pairs'])||measure.protocolDigest!==m.protocolDigest||!Array.isArray(measure.pairs)||measure.pairs.length!==n)return null;
  const runIds=new Set(m.baselineRunIds), gains=[];
  for(let i=0;i<n;i++){
    const x=measure.pairs[i];
    if(!shape(x,['pairId','baselineRunId','candidateRunId','baselineArtifactDigest','candidateArtifactDigest','contextDigest','baseline','candidate','guards'])||x.pairId!==m.pairIds[i]||x.baselineRunId!==m.baselineRunIds[i]||!digest(x.candidateRunId)||runIds.has(x.candidateRunId)||x.baselineArtifactDigest!==d.baselineArtifactDigest||x.candidateArtifactDigest!==o.candidateArtifactDigest||x.contextDigest!==d.contextDigest||x.baseline!==m.baseline[i]||!nonnegative(x.candidate)||!Array.isArray(x.guards)||x.guards.length!==m.guardrails.length)return null;
    runIds.add(x.candidateRunId);
    for(let j=0;j<m.guardrails.length;j++){
      const g=m.guardrails[j], v=x.guards[j];
      if(!shape(v,['metric','baseline','candidate'])||v.metric!==g.metric||v.baseline!==g.baseline[i]||!nonnegative(v.candidate))return null;
      const before=BigInt(v.baseline),after=BigInt(v.candidate),t=BigInt(g.maxRegressionBps);
      if(g.direction==='down'?after*10000n>before*(10000n+t):after*10000n<before*(10000n-t))return null;
    }
    const before=BigInt(x.baseline),after=BigInt(x.candidate);
    gains.push({before,gain:m.direction==='down'?before-after:after-before});
  }
  return sorted(m.milestones.filter(t=>gains.every(g=>g.gain>=BigInt(t.minimumAbsolute)&&g.gain*10000n>=g.before*BigInt(t.minimumRelativeBps))).map(t=>t.unit));
}
function boundUnits(detail,d){
  const old=BigInt(detail.oldNumerator),now=BigInt(detail.newNumerator), gain=detail.direction==='lower'?now-old:old-now;
  return sorted(d.bound.milestones.filter(t=>gain>=BigInt(t.minimumAbsolute)).map(t=>t.unit));
}
function amountFor(n,r){
  if(!n)return {reason:'no_new_verified_outcome',status:'ineligible'};
  if(!r)return {reason:'calibrated_rate_missing',status:'pending'};
  if(n>=r.exceptionalFrom){
    if(r.exceptionalRateMinor===null)return {reason:'exceptional_rate_missing',status:'pending'};
    const amount=2000n+BigInt(n-r.exceptionalFrom+1)*BigInt(r.exceptionalRateMinor);
    if(amount>BigInt(Number.MAX_SAFE_INTEGER))return {reason:'amount_outside_exact_range',status:'held'};
    return {band:'exceptional',amountMinor:Number(amount)};
  }
  const band=r.thresholds.findLast(x=>n>=x.minimumUnits)?.band;
  return band?{band,amountMinor:ORDINARY[band]}:{reason:'below_calibrated_threshold',status:'ineligible'};
}
function divide(amount,ids,effect){
  if(ids.length>amount)return null;
  const a=BigInt(amount), n=BigInt(ids.length),base=a/n,rem=a%n;
  return ids.map((beneficiaryId,i)=>({beneficiaryId,entitlementId:hash(['lts.expansion.entitlement.v1',effect,beneficiaryId]),minor:Number(base+(BigInt(i)<rem?1n:0n))}));
}
const commonPacket=['frontier','outcome','clock','comparison','identity','accounting'];
const strip=(r,reason,status)=>{const {candidate,authorities,...base}=r;return {...base,status,reasons:[reason],valuation:null,earned:false,issuanceEnabled:false};};
const candidateBasis=(v)=>hash(['lts.expansion.basis.v1',v.workId,v.achievementDigest,v.policyDigest,v.newUnits,v.band,v.amountMinor,v.allocations]);

/** Config is separately supplied by a trusted offline reviewer, never by a contributor.
 * All policy inputs are immutable snapshots. Only synthetic policies may enter this evaluator.
 */
export function createExpansionEvaluator({policyBytes,registryBytes,policyDigest,registryDigest,approval,trust,asOf,cutId}){
  const p=readBytes(policyBytes,policyDigest,256*1024), registry=readBytes(registryBytes,registryDigest,2*1024*1024);
  const rules=readRules(p), domains=readRegistry(registry,p);
  if(p.registryDigest!==registryDigest||!positive(asOf)||!digest(cutId)||!(trust instanceof Map))throw new TypeError('unbound_reviewer_configuration');
  const grants=new Map([...trust].map(([key,v])=>[key,{...v}]));
  const auth=JSON.parse(canonical(approval));
  const ap=auth.body;
  if(!trusted(auth,kinds.approval,grants,asOf)||!shape(ap,['policyDigest','registryDigest','qualification','validationDigest','authorizationDigest'])||ap.policyDigest!==policyDigest||ap.registryDigest!==registryDigest||ap.qualification!=='synthetic-only'||!digest(ap.validationDigest)||!digest(ap.authorizationDigest))throw new TypeError('unapproved_shadow_contract');
  function candidate(packet){
    if(!shape(packet,commonPacket))return held('unexpected_or_missing_packet_fields');
    const {frontier,outcome,clock,comparison,identity}=packet;
    if(!trusted(frontier,kinds.frontier,grants,asOf)||!trusted(outcome,kinds.outcome,grants,asOf)||!trusted(clock,kinds.clock,grants,asOf)||!trusted(comparison,kinds.comparison,grants,asOf)||!independent([auth,frontier,outcome,clock,comparison],grants))return pending('independent_authenticated_evidence_missing');
    const f=frontier.body,o=outcome.body,c=clock.body,x=comparison.body;
    if(!shape(f,['registryDigest','domainDigest','cutId','before','baselineArtifactDigest','contextDigest'])||f.registryDigest!==registryDigest||f.cutId!==cutId||!domains.has(f.domainDigest))return held('comparison_frontier_unresolved');
    const d=domains.get(f.domainDigest),s=ROUTES[d.category];
    const base={category:d.category,targetId:d.targetId,workId:scopeId(d),purposeId:PURPOSE,domainDigest:f.domainDigest};
    if(f.baselineArtifactDigest!==d.baselineArtifactDigest||f.contextDigest!==d.contextDigest||!same(f.before,d.before))return held('frontier_does_not_match_registered_baseline',base);
    if(!shape(o,['domainDigest','frontierDigest','candidateArtifactDigest','claimDigest','verificationDigest','contextDigest','eventOrdinal','observedActors'])||o.domainDigest!==f.domainDigest||o.frontierDigest!==factDigest(frontier)||![o.candidateArtifactDigest,o.claimDigest,o.verificationDigest].every(digest)||o.candidateArtifactDigest===d.baselineArtifactDigest||o.contextDigest!==d.contextDigest||!positive(o.eventOrdinal)||o.eventOrdinal< p.effectiveFrom||o.eventOrdinal>=p.effectiveBefore||o.eventOrdinal>asOf||o.eventOrdinal<=d.registeredOrdinal||!sortedUnique(o.observedActors,github,50)||!o.observedActors.length)return held('exact_outcome_or_effective_window_unresolved',base);
    if(!shape(c,['subjectDigest','clockDomainDigest','eventOrdinal'])||c.subjectDigest!==factDigest(outcome)||c.clockDomainDigest!==p.clockDomainDigest||c.eventOrdinal!==o.eventOrdinal)return held('effective_time_binding_mismatch',base);
    if(!shape(x,['outcomeDigest','frontierDigest','achievementDigest','witnessedFacts','details','attained','measurements'])||x.outcomeDigest!==factDigest(outcome)||x.frontierDigest!==factDigest(frontier)||!digest(x.achievementDigest))return held('semantic_comparison_binding_mismatch',base);
    const scoped={...base,achievementDigest:x.achievementDigest,eventOrdinal:o.eventOrdinal};
    if(!shape(x.witnessedFacts,s.facts)||!Object.values(x.witnessedFacts).every(digest))return pending('required_route_witness_missing',scoped);
    const attained=normalize(x.attained,d);
    if(!attained||!subset(d.before,attained))return held('unknown_or_regressed_comparison_units',scoped);
    const newUnits=attained.filter(u=>!d.before.includes(u));
    const invalid=validatePredicates(s,x.details,{d,o,newUnits});
    if(invalid)return held(invalid,scoped);
    if(s.engine.startsWith('metric:')){const computed=metricUnits(x.measurements,d,o);if(!computed||!same(computed,newUnits))return held('matched_measurement_or_guardrail_failed',scoped);}
    else {if(x.measurements!==null)return held('unexpected_measurements',scoped);if(s.engine==='bound'&&!same(boundUnits(x.details.bound,d),newUnits))return held('bound_gain_units_mismatch',scoped);}
    const facts={...scoped,newUnits,authenticated:true};
    const rate=amountFor(newUnits.length,rules.get(d.category));
    if(rate.reason)return {...pending(rate.reason,facts),status:rate.status};
    const i=identity?.body;
    if(!trusted(identity,kinds.identity,grants,asOf)||!independent([auth,frontier,outcome,clock,comparison,identity],grants)||!shape(i,['outcomeDigest','comparisonDigest','observedActors','beneficiaries','ownership','ownershipWitnessDigest'])||i.outcomeDigest!==factDigest(outcome)||i.comparisonDigest!==factDigest(comparison)||!same(i.observedActors,o.observedActors)||!sortedUnique(i.beneficiaries,github,50)||!i.beneficiaries.length||i.ownership!==(i.beneficiaries.length===1?'sole':'joint-equal-complete')||!digest(i.ownershipWitnessDigest))return held('beneficiary_entitlement_unresolved',facts);
    const allocations=divide(rate.amountMinor,i.beneficiaries,base.workId);
    if(!allocations)return held('allocation_would_create_zero_share',facts);
    const valuation={policyId:'lts-expansion-shadow',policyRevision:p.revision,policyDigest,ruleId:`expansion-${d.category.toLowerCase()}-v1`,workId:base.workId,purposeId:PURPOSE,achievementDigest:x.achievementDigest,newUnits,band:rate.band,amountMinor:rate.amountMinor,allocations,evidenceDigest:hash([factDigest(auth),factDigest(frontier),factDigest(outcome),factDigest(clock),factDigest(comparison),factDigest(identity)])};
    return {...pending('complete_cut_and_accounting_required',facts),status:'private-candidate',candidate:valuation,candidateDigest:hash(valuation),basisDigest:candidateBasis(valuation),accountingScopeDigest:d.accountingScopeDigest,authorities:[auth,frontier,outcome,clock,comparison,identity]};
  }
  function safeCandidate(packet){try{return candidate(packet);}catch{return held('malformed_or_out_of_budget_evidence');}}
  // Private handoff to the independent accounting verifier, never public/earned output.
  function prepareAccounting(packet){const r=safeCandidate(packet);const {authorities,...safe}=r;return safe;}
  function evaluated(packet){
    const r=safeCandidate(packet);if(!r.candidate)return r;
    const a=packet.accounting?.body;
    if(!trusted(packet.accounting,kinds.accounting,grants,asOf)||!independent([...r.authorities,packet.accounting],grants)||!shape(a,['workId','achievementDigest','candidateDigest','policyDigest','accountingScopeDigest','cutId','disposition'])||a.workId!==r.workId||a.achievementDigest!==r.achievementDigest||a.candidateDigest!==r.candidateDigest||a.policyDigest!==policyDigest||a.accountingScopeDigest!==r.accountingScopeDigest||a.cutId!==cutId)return {...r,status:'held',reasons:['accounting_scope_or_authority_unresolved']};
    if(a.disposition==='equivalent')return {...r,status:'prior-equivalent',reasons:['equivalent_prior_compensation']};
    if(a.disposition!=='clear')return {...r,status:'held',reasons:['accounting_overlap_unresolved']};
    return {...r,status:'ready',reasons:['awaiting_complete_cut']};
  }
  function review(packets,cut){
    // Only this function returns hypothetical valuations. It never writes any state.
    if(!Array.isArray(packets)||packets.length>256||!trusted(cut,kinds.cut,grants,asOf))return {status:'held',reason:'complete_cut_missing',records:[]};
    const b=cut.body;
    if(!shape(b,['cutId','policyDigest','registryDigest','members','prior','unresolvedEffects','unresolvedAchievements','complete'])||b.cutId!==cutId||b.policyDigest!==policyDigest||b.registryDigest!==registryDigest||b.complete!==true||!sortedUnique(b.members,digest,256)||!sortedUnique(b.unresolvedEffects,work,256)||!sortedUnique(b.unresolvedAchievements,digest,256)||!Array.isArray(b.prior)||b.prior.length>64)return {status:'held',reason:'complete_cut_binding_mismatch',records:[]};
    const priorWork=new Map(),priorAchievement=new Map(),priorUnit=new Map();
    for(const r of b.prior){
      if(!shape(r,['workId','achievementDigest','newUnits','basisDigest'])||!priorWorkId(r.workId)||!digest(r.achievementDigest)||!digest(r.basisDigest)||!sortedUnique(r.newUnits,digest,64)||!r.newUnits.length||priorWork.has(r.workId)||priorAchievement.has(r.achievementDigest)||r.newUnits.some(u=>priorUnit.has(u)))return {status:'held',reason:'prior_coverage_conflict',records:[]};
      priorWork.set(r.workId,r);priorAchievement.set(r.achievementDigest,r);for(const u of r.newUnits)priorUnit.set(u,r);
    }
    const dedup=new Map(packets.map(p=>[packetDigest(p),p]));
    if(!same([...dedup.keys()].sort(),b.members))return {status:'held',reason:'complete_cut_membership_mismatch',records:[]};
    if(!independent([auth,cut],grants))return {status:'held',reason:'cut_authority_not_independent',records:[]};
    // A cut signature must be independent of every authenticated receipt in the cut.
    for(const [,p] of dedup){
      const relevant=commonPacket.map(k=>p?.[k]).filter(x=>x&&grants.has(x.issuer)&&trusted(x,x.kind,grants,asOf));
      if(relevant.some(x=>!independent([x,cut],grants)))return {status:'held',reason:'cut_authority_not_independent',records:[]};
    }
    const rows=[...dedup].sort(([a],[b])=>ord(a,b)).map(([receiptDigest,p])=>({receiptDigest,...evaluated(p)}));
    const groups=new Map(), achievements=new Map(), units=new Map(), contested=new Set();
    for(const r of rows.filter(r=>r.authenticated)){
      if(!groups.has(r.workId))groups.set(r.workId,[]);groups.get(r.workId).push(r);
      for(const [key,map] of [[r.achievementDigest,achievements],...r.newUnits.map(u=>[u,units])]){
        if(!map.has(key))map.set(key,new Set());map.get(key).add(r.workId);
      }
    }
    for(const map of [achievements,units])for(const owners of map.values())if(owners.size>1)for(const w of owners)contested.add(w);
    const final=new Map();
    for(const [w,group] of groups){
      const mark=(why,status='held')=>group.forEach(r=>final.set(r.receiptDigest,strip(r,why,status)));
      if(contested.has(w)||b.unresolvedEffects.includes(w)||group.some(r=>b.unresolvedAchievements.includes(r.achievementDigest))){mark('semantic_overlap_unresolved');continue;}
      // Compare semantic basis and real prior coverage before treating alternate receipt bytes as duplicates.
      const overlaps=new Set(group.flatMap(r=>[priorWork.get(w),priorAchievement.get(r.achievementDigest),...r.newUnits.map(u=>priorUnit.get(u))]).filter(Boolean));
      if(overlaps.size){
        const prior=[...overlaps][0];
        if(overlaps.size===1&&group.every(r=>['ready','prior-equivalent'].includes(r.status)&&r.workId===prior.workId&&r.achievementDigest===prior.achievementDigest&&same(r.newUnits,prior.newUnits)&&r.basisDigest===prior.basisDigest))mark('equivalent_prior_compensation','duplicate');
        else mark('prior_compensation_overlap_or_conflict');continue;
      }
      if(group.every(r=>!r.candidate)){const identities=new Set(group.map(r=>hash([r.achievementDigest,r.newUnits])));if(identities.size>1)mark('conflicting_authenticated_outcomes');else for(const r of group)final.set(r.receiptDigest,strip(r,r.reasons[0],r.status));continue;}
      if(group.some(r=>r.status!=='ready')||new Set(group.map(r=>r.basisDigest)).size!==1){mark('conflicting_or_incomplete_effect_evidence');continue;}
      const ordered=[...group].sort((a,b)=>a.eventOrdinal-b.eventOrdinal||ord(a.receiptDigest,b.receiptDigest));
      const winner=ordered[0];
      final.set(winner.receiptDigest,{...strip(winner,'verified_complete_cut_hypothetical_only','hypothetical'),valuation:winner.candidate});
      for(const r of ordered.slice(1))final.set(r.receiptDigest,strip(r,'equivalent_observation_same_effect','duplicate'));
    }
    return {status:'complete-shadow-review',cutDigest:factDigest(cut),policyDigest,registryDigest,records:rows.map(r=>final.get(r.receiptDigest)??strip(r,r.reasons[0],r.status)),earned:false,issuanceEnabled:false};
  }
  return Object.freeze({prepareAccounting,reviewCompleteCut(packets,cut){try{return review(packets,cut);}catch{return {status:'held',reason:'malformed_or_out_of_budget_complete_cut',records:[]};}},routeStatus(category){return Object.hasOwn(FROZEN,category)?'delegate-frozen':Object.hasOwn(ROUTES,category)?'expansion-candidate':'unsupported';},policyDigest,registryDigest});
}
