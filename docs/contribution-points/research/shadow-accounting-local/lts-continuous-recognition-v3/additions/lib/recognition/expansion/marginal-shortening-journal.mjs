// Synthetic-only journal input adapter. Reuses V3's signature-verified
// submission priority and proof-length frontier, derives exact minor units.
// This is not a production authority or an award command.
import { canonical,digest,factDigest,github,hash,independent,positive,shape,sortedUnique,trusted } from './wire.mjs';
import { evaluateProofShortening,shorteningSelectionDigest } from './proof-shortening.mjs';
import { resolveSubmissionPriority } from './submission-priority.mjs';
export const MARGINAL_PURPOSE='e01:marginal-shortening-shadow';
export const MARGINAL_RULE='e01-marginal-cumulative-v1';
export const MARGINAL_POLICY='lts-e01-marginal-shadow';
export const MARGINAL_KIND='e01-marginal-complete-ownership';
const held=reason=>({status:'held',reason,earned:false,issuanceEnabled:false,postingAuthorized:false});
export const shorteningWork=(scope,effect)=>'e01m:'+hash(['lts.e01.marginal-work.v1',scope,effect]);
// Intervals within this one scope are disjoint by the low-water calculation.
// Distinct families can be compared only with independent semantic evidence.
export const shorteningUnit=(scope,oldBest,newBest)=>hash(['lts.e01.marginal-length-interval.v1',scope,oldBest,newBest]);
export function prepareMarginalJournal(input,config){
  try{
    const {priorityInput,priorityConfig,policy,frontier,measurements,ownership}=input??{};
    const ref=evaluateProofShortening({priorityInput,priorityConfig,policy,frontier,measurements},config);
    if(ref.status!=='complete-shortening-reference')return held(ref.reason);
    const pr=resolveSubmissionPriority(priorityInput,priorityConfig);
    if(pr.status!=='complete-priority-review'||!Array.isArray(ownership)||ownership.length!==ref.awards.length)return held('marginal_ownership_census_incomplete');
    const {trust,asOf}=config,scope=frontier.body.scopeDigest;
    const byEffect=new Map();
    for(const r of ownership){
      if(!trusted(r,MARGINAL_KIND,trust,asOf)||!independent([policy,frontier,priorityInput.cut,priorityInput.schedule,r],trust)||
         priorityInput.entries.some(e=>[e.admission,e.verdict,e.effect].some(x=>!independent([r,x],trust)))||
         measurements.some(m=>!independent([r,m],trust)))return held('marginal_ownership_authority_unresolved');
      const b=r.body;
      if(!shape(b,['effectDigest','selectionDigest','beneficiaries','ownership','witnessDigest'])||!digest(b.effectDigest)||!digest(b.selectionDigest)||!digest(b.witnessDigest)||
        !sortedUnique(b.beneficiaries,github,50)||!b.beneficiaries.length||
        b.ownership!==(b.beneficiaries.length===1?'sole':'joint-equal-complete')||byEffect.has(b.effectDigest))return held('marginal_ownership_unresolved');
      byEffect.set(b.effectDigest,r);
    }
    const rows=[];
    for(const award of ref.awards){
      const d=pr.decisions.find(x=>x.effectDigest===award.effectDigest),o=byEffect.get(award.effectDigest),m=measurements.find(x=>x.body.effectDigest===award.effectDigest);
      if(!o||!m||o.body.selectionDigest!==shorteningSelectionDigest(pr,d))return held('marginal_ownership_binding_mismatch');
      const beneficiaries=o.body.beneficiaries,amount=award.marginalMinor;
      // Record zero-increment submissions too. They affect the low-water mark
      // but never open an award. Positive allocations must conserve exactly.
      if(amount>0&&amount<beneficiaries.length)return held('marginal_amount_below_joint_allocation_granularity');
      const workId=shorteningWork(scope,award.effectDigest),newUnits=amount>0?[shorteningUnit(scope,award.previousBestChars,award.bestChars)]:[];
      const sourceDigest=hash(['lts.e01.marginal-source.v1',factDigest(policy),factDigest(frontier),pr.cutDigest,shorteningSelectionDigest(pr,d),factDigest(m),factDigest(o)]);
      const valuation=amount===0?null:{policyId:MARGINAL_POLICY,policyRevision:'fixture-e01-marginal-v1',policyDigest:ref.policyDigest,
        ruleId:MARGINAL_RULE,workId,purposeId:MARGINAL_PURPOSE,band:'marginal',amountMinor:amount,evidenceDigest:sourceDigest,
        achievementDigest:award.effectDigest,newUnits,allocations:beneficiaries.map((beneficiaryId,i)=>({beneficiaryId,
          entitlementId:hash(['lts.expansion.entitlement.v1',workId,beneficiaryId]),minor:Math.floor(amount/beneficiaries.length)+Number(i<amount%beneficiaries.length)}))};
      const valuationDigest=valuation&&hash(valuation),accountingDigest=valuation&&hash(['lts.e01.marginal-accounting.v1',valuationDigest,sourceDigest,ref.priorityCutDigest]);
      rows.push({effectDigest:award.effectDigest,selection:d.selection,selectionDigest:shorteningSelectionDigest(pr,d),measurement:m,ownership:o,
        previousBestChars:award.previousBestChars,bestChars:award.bestChars,cumulativeMinor:award.cumulativeMinor,marginalMinor:amount,
        sourceDigest,valuation,valuationDigest,accountingDigest});
    }
    const doc={schema:'lts.e01.marginal-journal-input.v1',mode:'synthetic-shadow-only',priorityCutDigest:ref.priorityCutDigest,policy,frontier,
      rows,totalMarginalMinor:ref.totalMarginalMinor,earned:false};
    const wire=canonical(doc,2*1024*1024);
    return {status:'prepared-marginal-shadow-cut',wire,digest:hash(doc,2*1024*1024),totalMinor:ref.totalMarginalMinor,earned:false,postingAuthorized:false};
  }catch{return held('marginal_malformed_or_over_budget');}
}
