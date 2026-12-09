// Review-only E01 reference. Marginal awards are not existing ordinary band awards.
// This module cannot authorize a movement or run Lean. Verification is retained evidence.
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { sha256, digest, factDigest, hash, independent, positive, shape, trusted } from './wire.mjs';
import { resolveSubmissionPriority } from './submission-priority.mjs';

export const PROOFLEN_BLOB='989a33b2cd9cbda33b76a0ce6d33d7b39129a264';
export const E01_KINDS=Object.freeze({policy:'e01-marginal-policy',frontier:'e01-complete-low-water-frontier',measurement:'e01-verified-comparison'});
const hold=reason=>({status:'held',reason,awards:[],earned:false,issuanceEnabled:false,postingAuthorized:false});
const BANDS=[50,300,1000,2000];
const ordinal=x=>Number.isSafeInteger(x)&&x>=0;

/** Measure exact UTF-8 bytes with the frozen repository's normalization, without checking proofs. */
export function measureProofPair(metricPath,baseline,candidate,python=process.platform==='win32'?'python':'python3'){
  const script=readFileSync(metricPath);
  if(createHash('sha1').update(`blob ${script.length}\0`).update(script).digest('hex')!==PROOFLEN_BLOB)throw new Error('proof_length_metric_changed');
  if(![baseline,candidate].every(b=>Buffer.isBuffer(b)&&b.length>0&&b.length<=1024*1024))throw new Error('proof_bytes_out_of_scope');
  const decoder=new TextDecoder('utf-8',{fatal:true,ignoreBOM:true});
  const input=JSON.stringify([decoder.decode(baseline),decoder.decode(candidate)]);
  const child=spawnSync(python,['-I','-B','-c',
    'import json,runpy,sys\nmetric=runpy.run_path(sys.argv[1])\nprint(json.dumps([len(metric["strip"](s)) for s in json.load(sys.stdin)]))',metricPath],
    {input,encoding:'utf8',timeout:5000,maxBuffer:16384,env:{PATH:process.env.PATH??'/usr/bin:/bin',...(process.env.SYSTEMROOT?{SYSTEMROOT:process.env.SYSTEMROOT}:{})}});
  if(child.error||child.status!==0)throw new Error('proof_length_measurement_failed');
  const [baselineChars,candidateChars]=JSON.parse(child.stdout);
  if(!positive(baselineChars)||!positive(candidateChars))throw new Error('empty_or_invalid_normalized_proof');
  return {metricDigest:sha256(script),baselineDigest:sha256(baseline),candidateDigest:sha256(candidate),baselineChars,candidateChars};
}

// Cumulative schedule, pinned BEFORE submissions: a single final reduction and
// several genuine incremental reductions of the same proof earn the same total.
// Rates below are caller configuration only through an independently signed
// synthetic policy. Never use these illustrative rates for real issuance.
function validPolicy(b){
  return shape(b,['mode','metricDigest','thresholds','exceptionalFromBps','exceptionalRateMinorPerChar'])&&
    b.mode==='synthetic-shadow-only'&&digest(b.metricDigest)&&Array.isArray(b.thresholds)&&b.thresholds.length===4&&
    b.thresholds.every((t,i)=>shape(t,['minimumChars','minimumBps','cumulativeMinor'])&&positive(t.minimumChars)&&t.minimumChars>=20&&
      positive(t.minimumBps)&&t.minimumBps>=500&&t.minimumBps<10000&&t.cumulativeMinor===BANDS[i]&&
      (!i||t.minimumChars>=b.thresholds[i-1].minimumChars&&t.minimumBps>b.thresholds[i-1].minimumBps))&&
    positive(b.exceptionalFromBps)&&b.exceptionalFromBps>b.thresholds[3].minimumBps&&b.exceptionalFromBps<10000&&
    (b.exceptionalRateMinorPerChar===null||positive(b.exceptionalRateMinorPerChar));
}
function cumulative(policy,anchor,chars){
  const saved=BigInt(anchor)-BigInt(chars),a=BigInt(anchor);
  if(saved<0n)return 0n;
  if(saved*10000n>=a*BigInt(policy.exceptionalFromBps)){
    if(policy.exceptionalRateMinorPerChar===null)return null;
    const floor=(a*BigInt(policy.exceptionalFromBps)+9999n)/10000n;
    return 2000n+(saved-floor+1n)*BigInt(policy.exceptionalRateMinorPerChar);
  }
  return BigInt(policy.thresholds.filter(t=>saved>=BigInt(t.minimumChars)&&saved*10000n>=a*BigInt(t.minimumBps)).at(-1)?.cumulativeMinor??0);
}
export const shorteningSelectionDigest=(priority,decision)=>hash(['lts.e01.priority-selection.v1',priority.cutDigest,decision.effectDigest,decision.selection]);

/** Qualify a complete target-local shortening cut, independent of check order.
 * Future compensation is the increase in a calibrated cumulative curve against
 * the prior low-water mark, not a band per submission. Small improvements can
 * cross a cumulative milestone; lengthening and later shortening cannot reset it.
 * Old unawarded gains are excluded from this prospective cut, not silently paid.
 */
export function evaluateProofShortening({priorityInput,priorityConfig,policy,frontier,measurements}={},config={}){
  try{
    const {trust,asOf,expectedPolicyDigest,expectedFrontierDigest}=config;
    if(!(trust instanceof Map)||!positive(asOf)||!digest(expectedPolicyDigest)||!digest(expectedFrontierDigest)||
      !trusted(policy,E01_KINDS.policy,trust,asOf)||factDigest(policy)!==expectedPolicyDigest||!validPolicy(policy.body)||
      !trusted(frontier,E01_KINDS.frontier,trust,asOf)||factDigest(frontier)!==expectedFrontierDigest||
      !independent([policy,frontier],trust))return hold('shortening_policy_or_frontier_unresolved');
    const f=frontier.body,p=policy.body;
    const fields=['scopeDigest','targetId','claimDigest','policyDigest','metricDigest','anchorArtifactDigest','anchorChars',
      'bestPriorArtifactDigest','bestPriorChars','through','completeHistory','coverageDigest'];
    if(!shape(f,fields)||typeof f.targetId!=='string'||!f.targetId||f.targetId.length>160||
      ![f.scopeDigest,f.claimDigest,f.anchorArtifactDigest,f.bestPriorArtifactDigest,f.coverageDigest].every(digest)||
      f.policyDigest!==expectedPolicyDigest||f.metricDigest!==p.metricDigest||f.completeHistory!==true||!positive(f.anchorChars)||!positive(f.bestPriorChars)||
      f.bestPriorChars>f.anchorChars||!ordinal(f.through)||f.through>=asOf||
      (f.bestPriorArtifactDigest===f.anchorArtifactDigest&&f.bestPriorChars!==f.anchorChars))return hold('shortening_low_water_history_incomplete');
    if(priorityConfig?.scopeDigest!==f.scopeDigest||priorityConfig?.asOf!==asOf||priorityConfig?.trust!==trust||
      !independent([policy,frontier,priorityInput?.cut,priorityInput?.schedule],trust))return hold('shortening_priority_scope_unresolved');
    const priority=resolveSubmissionPriority(priorityInput,priorityConfig);
    if(priority.status!=='complete-priority-review')return hold(priority.reason);
    // Any unresolved possible shortening in this target-local cut can change the
    // allocation of residual length benefit. Do not book a faster checked sibling.
    if(priority.decisions.some(d=>['held','pending'].includes(d.status)))return hold('earlier_shortening_coverage_unresolved');
    const selected=priority.decisions.filter(d=>d.status==='priority-selected');
    if(!Array.isArray(measurements)||measurements.length!==selected.length||measurements.length>256)return hold('shortening_measurement_census_incomplete');
    const byEffect=new Map();
    for(const receipt of measurements){
      if(!trusted(receipt,E01_KINDS.measurement,trust,asOf)||!independent([policy,frontier,priorityInput.cut,priorityInput.schedule,receipt],trust)||
        priorityInput.entries.some(entry=>[entry.admission,entry.verdict,entry.effect].some(e=>!independent([receipt,e],trust))))return hold('shortening_measurement_authority_unresolved');
      const m=receipt.body;
      if(!shape(m,['effectDigest','selectionDigest','artifactDigest','claimDigest','metricDigest','normalizedChars','frontierDigest',
        'verificationDigest','assurancePreserved','practicalBenefitVerified','comparisonWitnessDigest'])||
        ![m.effectDigest,m.selectionDigest,m.artifactDigest,m.claimDigest,m.verificationDigest,m.comparisonWitnessDigest].every(digest)||
        m.metricDigest!==f.metricDigest||m.frontierDigest!==expectedFrontierDigest||!positive(m.normalizedChars)||
        m.assurancePreserved!==true||m.practicalBenefitVerified!==true||byEffect.has(m.effectDigest))return hold('shortening_comparison_unresolved');
      byEffect.set(m.effectDigest,m);
    }
    const rows=[];
    const lengths=new Map([[f.anchorArtifactDigest,f.anchorChars],[f.bestPriorArtifactDigest,f.bestPriorChars]]);
    for(const d of selected){
      const s=d.selection,m=byEffect.get(d.effectDigest);
      if(!m||m.selectionDigest!==shorteningSelectionDigest(priority,d)||s.targetId!==f.targetId||s.claimDigest!==f.claimDigest||
        m.artifactDigest!==s.artifactDigest||m.claimDigest!==s.claimDigest||!s.verificationDigests.includes(m.verificationDigest)||
        s.policyDigest!==expectedPolicyDigest||s.admittedFrom<=f.through||
        (lengths.has(m.artifactDigest)&&lengths.get(m.artifactDigest)!==m.normalizedChars))return hold('shortening_selection_or_measurement_binding_mismatch');
      lengths.set(m.artifactDigest,m.normalizedChars);
      rows.push({effectDigest:d.effectDigest,...s,normalizedChars:m.normalizedChars});
    }
    rows.sort((a,b)=>a.admittedFrom-b.admittedFrom||a.admittedThrough-b.admittedThrough||a.effectDigest.localeCompare(b.effectDigest));
    // Do not guess which contribution first attained an increment when the
    // independent ingress clocks overlap. Holds are preferable to random credit.
    for(let i=1;i<rows.length;i++)if(rows[i-1].admittedThrough>=rows[i].admittedFrom)return hold('shortening_admission_order_ambiguous');
    let best=f.bestPriorChars;const opening=cumulative(p,f.anchorChars,best);
    if(opening===null)return hold('prior_exceptional_shortening_unresolved');
    let current=opening;
    const awards=[];
    for(const row of rows){
      const previousBest=best;
      best=Math.min(best,row.normalizedChars);
      const next=cumulative(p,f.anchorChars,best);
      if(next===null||next>BigInt(Number.MAX_SAFE_INTEGER))return hold('exceptional_shortening_rate_unqualified');
      const marginal=next-current;
      if(marginal<0n)return hold('shortening_curve_not_monotonic');
      awards.push({...row,previousBestChars:previousBest,bestChars:best,
        newRecordLowChars:previousBest-best,cumulativeMinor:Number(next),marginalMinor:Number(marginal),
        status:marginal>0n?'hypothetical-increment':'no_new_compensable_threshold',earned:false,postingAuthorized:false});
      current=next;
    }
    return {status:'complete-shortening-reference',priorityCutDigest:priority.cutDigest,policyDigest:expectedPolicyDigest,
      openingBestChars:f.bestPriorChars,closingBestChars:best,totalMarginalMinor:Number(current-opening),awards,
      earned:false,issuanceEnabled:false,postingAuthorized:false};
  }catch{return hold('malformed_or_out_of_budget_shortening_evidence');}
}
