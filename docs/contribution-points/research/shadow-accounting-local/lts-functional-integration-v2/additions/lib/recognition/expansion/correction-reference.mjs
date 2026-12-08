// Non-posting first-correction reference for an exact previously booked expansion
// effect. General correction chains, PostgreSQL writes and public projection are
// deliberately outside this module. No amount or share is selected by an operator.
import { createExpansionEvaluator, packetDigest } from './evaluator.mjs';
import { canonical, digest, factDigest, hash, independent, shape, trusted, same } from './wire.mjs';
const held=reason=>({status:'held',reason,plan:null,earned:false,issuanceEnabled:false,postingAuthorized:false});
function need(test,reason){if(!test)throw new Error(reason);}
const sameJSON=(a,b)=>canonical(a,2*1024*1024)===canonical(b,2*1024*1024);
const authorities=(config,packet,cut)=>[config.approval,packet.frontier,packet.outcome,packet.clock,packet.comparison,packet.identity,packet.accounting,cut];
function exactReview(config,packet,cut){
 const r=createExpansionEvaluator(config).reviewCompleteCut([packet],cut);
 need(r.status==='complete-shadow-review'&&r.records.length===1&&r.records[0].status==='hypothetical','original_policy_exact_review_unresolved');
 const row=r.records[0];need(row.receiptDigest===packetDigest(packet)&&row.earned===false&&row.issuanceEnabled===false,'nonshadow_review_or_receipt_changed');return row;
}
function delta(old,next){
 const a=new Map(old.allocations.map(r=>[r.beneficiaryId,BigInt(r.minor)])),b=new Map(next.map(r=>[r.beneficiaryId,BigInt(r.minor)]));
 return [...new Set([...a.keys(),...b.keys()])].sort().map(beneficiaryId=>({beneficiaryId,entitlementId:hash(['lts.expansion.entitlement.v1',old.workId,beneficiaryId]),minorDelta:Number((b.get(beneficiaryId)??0n)-(a.get(beneficiaryId)??0n))})).filter(r=>r.minorDelta!==0);
}
/** An independent retained head and decision are explicit authority inputs.
 * First correction only: the signed head must bind the original movement and
 * original valuation, not merely a caller-supplied amount or a stale digest.
 * Re-evaluate the exact proof under its original policy and admission ordinal.
 */
export function prepareFirstExpansionCorrection({originalPacket,originalCut,head,decision,replacementPacket=null,replacementCut=null,invalidation=null}={},config={}){
 try{
  const {trust,asOf}=config;need(trust instanceof Map,'correction_authority_unresolved');
  const before=exactReview(config,originalPacket,originalCut),old=before.valuation,orig=originalPacket.outcome.body;
  const h=head?.body,d=decision?.body;
  need(trusted(head,'correction-original-head',trust,asOf)&&trusted(decision,'correction-review',trust,asOf)&&
   independent([...authorities(config,originalPacket,originalCut),head,decision],trust),'correction_authority_unresolved');
  need(shape(h,['mode','workId','achievementDigest','policyDigest','originalMovementDigest','latestMovementDigest','valuationDigest','sourceCutDigest','complete','earned'])&&h.mode==='synthetic-shadow-only'&&h.complete===true&&h.earned===false&&
   h.workId===old.workId&&h.achievementDigest===old.achievementDigest&&h.policyDigest===old.policyDigest&&digest(h.originalMovementDigest)&&h.latestMovementDigest===h.originalMovementDigest&&h.valuationDigest===before.candidateDigest&&h.sourceCutDigest===factDigest(originalCut),'correction_requires_exact_original_latest_head');
  need(shape(d,['headDigest','originalPacketDigest','originalArtifactDigest','claimDigest','eventOrdinal','disposition','replacementPacketDigest','invalidationDigest','reasonDigest'])&&d.headDigest===factDigest(head)&&d.originalPacketDigest===packetDigest(originalPacket)&&d.originalArtifactDigest===orig.candidateArtifactDigest&&d.claimDigest===orig.claimDigest&&d.eventOrdinal===orig.eventOrdinal&&digest(d.reasonDigest),'correction_decision_not_bound');
  let after=null,amount=0,allocations=[],retainedUnits=[];
  if(d.disposition==='correct-verified-value'){
   need(invalidation===null&&d.invalidationDigest===null&&replacementPacket&&replacementCut&&d.replacementPacketDigest===packetDigest(replacementPacket),'correction_replacement_missing');
   // Each authority remains independent of the two new head/review authorities.
   need(independent([...authorities(config,replacementPacket,replacementCut),head,decision],trust),'replacement_authority_unresolved');
   const revised=exactReview(config,replacementPacket,replacementCut);after=revised.valuation;const o=replacementPacket.outcome.body;
   need(['domainDigest','candidateArtifactDigest','claimDigest','contextDigest','eventOrdinal'].every(k=>orig[k]===o[k])&&same(orig.observedActors,o.observedActors)&&
    ['policyId','policyRevision','policyDigest','ruleId','workId','purposeId','achievementDigest'].every(k=>old[k]===after[k]),'correction_scope_or_original_policy_changed');
   need(after.newUnits.every(u=>old.newUnits.includes(u))&&after.amountMinor<=old.amountMinor,'new_value_requires_distinct_compensation_review');
   need(!sameJSON([old.newUnits,old.amountMinor,old.allocations],[after.newUnits,after.amountMinor,after.allocations])&&old.evidenceDigest!==after.evidenceDigest,'correction_has_no_verified_change');
   amount=after.amountMinor;allocations=after.allocations;retainedUnits=after.newUnits;
  }else if(d.disposition==='reverse-invalid-effect'){
   const i=invalidation?.body;
   need(replacementPacket===null&&replacementCut===null&&d.replacementPacketDigest===null&&trusted(invalidation,'correction-exact-invalidity',trust,asOf)&&
    independent([...authorities(config,originalPacket,originalCut),head,decision,invalidation],trust)&&d.invalidationDigest===factDigest(invalidation)&&
    shape(i,['originalPacketDigest','artifactDigest','claimDigest','achievementDigest','invalidityEvidenceDigest','conclusion'])&&i.originalPacketDigest===d.originalPacketDigest&&i.artifactDigest===orig.candidateArtifactDigest&&i.claimDigest===orig.claimDigest&&i.achievementDigest===old.achievementDigest&&digest(i.invalidityEvidenceDigest)&&i.conclusion==='verified-original-effect-invalid','reversal_requires_exact_independent_invalidity');
  }else throw new Error('unknown_correction_disposition');
  const deltas=delta(old,allocations);need(deltas.reduce((n,r)=>n+BigInt(r.minorDelta),0n)===BigInt(amount)-BigInt(old.amountMinor),'correction_not_conserving');
  const plan={schema:'lts.expansion.first-correction.nonposting.v1',workId:old.workId,achievementDigest:old.achievementDigest,policyDigest:old.policyDigest,originalMovementDigest:h.originalMovementDigest,previousMovementDigest:h.latestMovementDigest,previousValuationDigest:h.valuationDigest,
   previousAmountMinor:old.amountMinor,amountMinor:amount,allocations,deltas,retainedUnits,reservedUnits:old.newUnits,disposition:d.disposition,headDigest:factDigest(head),reviewDigest:factDigest(decision),replacementValuationDigest:after?hash(after):null,invalidationDigest:d.invalidationDigest,earned:false,issuanceEnabled:false,postingAuthorized:false};
  return {status:'prepared-nonposting-correction',plan,planDigest:hash(plan),earned:false,issuanceEnabled:false,postingAuthorized:false};
 }catch(e){return held(e instanceof Error?e.message:'malformed_correction_evidence');}
}
