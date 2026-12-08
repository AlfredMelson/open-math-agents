// Local shadow-only correction preparation. The database must independently
// recompute the valuation, authenticate custody, and compare the actual head.
import { createExpansionEvaluator, packetDigest } from './evaluator.mjs';
import { canonical, digest, factDigest, hash, independent, shape, trusted, github, sortedUnique } from './wire.mjs';
const PURPOSE='expanded-recognition-shadow';
const fields=['policyId','policyRevision','policyDigest','ruleId','workId','purposeId','achievementDigest'];
const same=(a,b)=>canonical(a,2097152)===canonical(b,2097152);
const ensure=(ok,reason)=>{if(!ok)throw new Error(reason);};
const held=reason=>({status:'held',reason,earned:false,postingAuthorized:false});
function exactReview(config,packet,cut,packets=[packet]){
  const r=createExpansionEvaluator(config).reviewCompleteCut(packets,cut,{processorCutDigest:cut.body.processorCutDigest??null});
  const row=r.records?.find(x=>x.receiptDigest===packetDigest(packet));
  ensure(r.status==='complete-shadow-review'&&row?.status==='hypothetical','revision_exact_review_unresolved');ensure(row.receiptDigest===packetDigest(packet)&&row.earned===false&&row.issuanceEnabled===false,'revision_receipt_changed');return row.valuation;
}
const authorities=(config,packet,cut)=>[config.approval,packet.frontier,packet.outcome,packet.clock,packet.comparison,packet.identity,packet.accounting,cut];
function shares(v){
  ensure(Number.isSafeInteger(v.amountMinor)&&v.amountMinor>0&&Array.isArray(v.allocations)&&v.allocations.length>=1&&v.allocations.length<=50,'revision_prior_amount_invalid');
  const ids=v.allocations.map(a=>a.beneficiaryId);ensure(sortedUnique(ids,github,50),'revision_prior_owners_invalid');
  const q=Math.floor(v.amountMinor/ids.length),r=v.amountMinor%ids.length;
  ensure(q>0&&v.allocations.every((a,i)=>shape(a,['beneficiaryId','entitlementId','minor'])&&a.entitlementId===hash(['lts.expansion.entitlement.v1',v.workId,a.beneficiaryId])&&a.minor===q+Number(i<r)),'revision_prior_allocations_invalid');
}
export function prepareExpansionRevision({originalPacket,originalCut,originalPackets=[originalPacket],current,head,decision,replacementPacket=null,replacementCut=null,invalidation=null}={},config={}){
 try{
  const old=exactReview(config,originalPacket,originalCut,originalPackets),o=originalPacket.outcome.body,{trust,asOf}=config;
  ensure(current&&shape(current,[...fields,'newUnits','band','amountMinor','allocations','evidenceDigest'])&&fields.every(k=>current[k]===old[k])&&same(current.newUnits,old.newUnits)&&digest(current.evidenceDigest)&&current.amountMinor<=old.amountMinor,'revision_prior_scope_changed');
  shares(current); // Zero is terminal in this candidate. No automatic reinstatement.
  const h=head?.body,d=decision?.body;
  ensure(trusted(head,'revision-head',trust,asOf)&&trusted(decision,'revision-decision',trust,asOf)&&independent([...authorities(config,originalPacket,originalCut),head,decision],trust),'revision_authority_unresolved');
  ensure(shape(h,['mode','workId','originalMovementDigest','previousMovementDigest','originalValuationDigest','previousValuationDigest','sourceCutDigest','complete','earned'])&&h.mode==='synthetic-shadow-only'&&h.complete===true&&h.earned===false&&h.workId===old.workId&&digest(h.originalMovementDigest)&&digest(h.previousMovementDigest)&&h.originalValuationDigest===hash(old)&&h.previousValuationDigest===hash(current)&&h.sourceCutDigest===factDigest(originalCut),'revision_head_unbound');
  ensure(shape(d,['headDigest','originalPacketDigest','originalArtifactDigest','claimDigest','eventOrdinal','disposition','replacementPacketDigest','invalidationDigest','reasonDigest'])&&d.headDigest===factDigest(head)&&d.originalPacketDigest===packetDigest(originalPacket)&&d.originalArtifactDigest===o.candidateArtifactDigest&&d.claimDigest===o.claimDigest&&d.eventOrdinal===o.eventOrdinal&&digest(d.reasonDigest),'revision_decision_unbound');
  let replacement=null,retainedUnits=[],amountMinor=0,allocations=[],band='reversed';
  if(d.disposition==='correct-verified-value'){
   ensure(replacementPacket&&replacementCut&&invalidation===null&&d.invalidationDigest===null&&d.replacementPacketDigest===packetDigest(replacementPacket)&&['prior','unresolvedEffects','unresolvedAchievements'].every(k=>Array.isArray(replacementCut.body?.[k])&&replacementCut.body[k].length===0),'revision_replacement_unbound');
   ensure(independent([...authorities(config,replacementPacket,replacementCut),head,decision],trust),'revision_replacement_authority_unresolved');
   replacement=exactReview(config,replacementPacket,replacementCut);const n=replacementPacket.outcome.body;
   const admission=x=>Object.fromEntries(Object.entries(x).filter(([k])=>!['frontierDigest','verificationDigest'].includes(k)));
   ensure(same(admission(o),admission(n))&&fields.every(k=>replacement[k]===old[k]),'revision_original_scope_or_policy_changed');
   ensure(replacement.newUnits.every(u=>old.newUnits.includes(u))&&replacement.amountMinor<=old.amountMinor,'revision_new_value_requires_distinct_review');
   retainedUnits=replacement.newUnits;amountMinor=replacement.amountMinor;allocations=replacement.allocations;band=replacement.band;
   ensure(!same([amountMinor,allocations],[current.amountMinor,current.allocations]),'revision_no_economic_change');
  }else if(d.disposition==='reverse-invalid-effect'){
   const i=invalidation?.body;
   ensure(replacementPacket===null&&replacementCut===null&&d.replacementPacketDigest===null&&trusted(invalidation,'revision-invalidity',trust,asOf)&&independent([...authorities(config,originalPacket,originalCut),head,decision,invalidation],trust)&&d.invalidationDigest===factDigest(invalidation)&&shape(i,['originalPacketDigest','artifactDigest','claimDigest','achievementDigest','invalidityEvidenceDigest','conclusion'])&&i.originalPacketDigest===d.originalPacketDigest&&i.artifactDigest===o.candidateArtifactDigest&&i.claimDigest===o.claimDigest&&i.achievementDigest===old.achievementDigest&&digest(i.invalidityEvidenceDigest)&&i.conclusion==='verified-original-effect-invalid','revision_invalidity_unbound');
  }else throw new Error('revision_unknown_disposition');
  // Keep the entire original newUnits inventory in the accounting wire as
  // the reserved identity; retainedUnits in the revision is the current verified scope.
  const valuation={...old,amountMinor,allocations,band,evidenceDigest:hash(['lts.expansion.revision-evidence.v1',factDigest(head),factDigest(decision),replacement?hash(replacement):null,d.invalidationDigest])};
  const doc={schema:'lts.expansion.revision.v1',mode:'synthetic-shadow-only',head,decision,replacementPacket,replacementCut,invalidation,retainedUnits,valuation,earned:false};
  const wire=canonical(doc,2097152),revisionDigest=hash(doc,2097152),valuationDigest=hash(valuation);
  return {status:'prepared-nonposting-revision',wire,digest:revisionDigest,payload:canonical(valuation),valuationDigest,accountingDigest:hash(['lts.expansion.revision-accounting.v1',revisionDigest,valuationDigest]),earned:false,postingAuthorized:false};
 }catch(e){return held(e instanceof Error?e.message:'revision_malformed');}
}
