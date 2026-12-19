import { generateKeyPairSync } from 'node:crypto';
import { signFact, factDigest, sha256, sorted } from '../../lib/recognition/expansion/wire.mjs';
import { PRIORITY_KINDS, SUBMISSION_CHANNELS, priorityEntryDigest, resolveSubmissionPriority } from '../../lib/recognition/expansion/submission-priority.mjs';
import { E01_KINDS, evaluateProofShortening, shorteningSelectionDigest } from '../../lib/recognition/expansion/proof-shortening.mjs';
export const h=s=>sha256(String(s));
export function priorityWorld({asOf=100,through=80,channels=[...SUBMISSION_CHANNELS],shortening=false,metricDigest=h('fixture-length-metric'),policyChange=false,aliasKeys={},grants={},rate=null,policyDigestOverride=null,claimDigestOverride=null}={}){
  const kinds={...PRIORITY_KINDS,...Object.fromEntries(channels.map(c=>['admit:'+c,'priority-admission:'+c])),
    ...(shortening?Object.fromEntries(Object.entries(E01_KINDS).map(([k,v])=>['e01:'+k,v])):{})};
  const keys=Object.fromEntries(Object.keys(kinds).map(k=>[k,generateKeyPairSync('ed25519')]));
  for(const [a,b] of Object.entries(aliasKeys))keys[a]=keys[b];
  const trust=new Map(Object.entries(kinds).map(([k,v])=>['fixture:'+k,{kind:v,publicKey:keys[k].publicKey,validFrom:1,validThrough:1000,revokedAt:null,...grants[k]}]));
  const sign=(k,b)=>signFact('fixture:'+k,kinds[k],b,keys[k].privateKey);
  const repositoryId=1471973920,scopeDigest=h('fixture-all-ingress-for-one-target'),clockDomainDigest=h('fixture-common-admission-clock'),targetId='fixture-interval-cover',claimDigest=claimDigestOverride??h('fixture unchanged mathematical claim');
  const policy=shortening?sign('e01:policy',{mode:'synthetic-shadow-only',metricDigest,thresholds:[
    {minimumChars:20,minimumBps:500,cumulativeMinor:50},{minimumChars:20,minimumBps:1500,cumulativeMinor:300},
    {minimumChars:20,minimumBps:3500,cumulativeMinor:1000},{minimumChars:20,minimumBps:6000,cumulativeMinor:2000}],
    exceptionalFromBps:8000,exceptionalRateMinorPerChar:rate}):null;
  const old=policy?factDigest(policy):(policyDigestOverride??h('old prospective policy')),next=h('new prospective policy');
  const schedule=sign('schedule',{clockDomainDigest,intervals:policyChange?[{from:20,before:50,policyDigest:old},{from:50,before:101,policyDigest:next}]:[{from:20,before:101,policyDigest:old}]});
  const verificationContexts=[h('fixture accepted verifier context')];
  const config={trust,asOf,repositoryId,scopeDigest,clockDomainDigest,channels,verificationContexts,expectedScheduleDigest:factDigest(schedule)};
  function entry(opts={}){
    const label=opts.label??'one',channel=opts.channel??'github-pr';
    const a={repositoryId,scopeDigest,channel,sourceId:opts.sourceId??`fixture/${h(label)}`,revisionDigest:opts.revisionDigest??h(label+' exact revision'),
      artifactDigest:opts.artifactDigest??h(label+' exact bytes'),claimDigest:opts.claimDigest??claimDigest,targetId:opts.targetId??targetId,
      actorId:opts.actorId??'github:101',clockDomainDigest,admittedFrom:opts.from??30,admittedThrough:opts.to??opts.from??30,
      witnessDigest:h(label+' provider admission witness'),live:opts.live??true};
    if(opts.admission)opts.admission(a);
    const admission=sign('admit:'+channel,a);
    const status=opts.verification??'verified';
    const v={admissionDigest:factDigest(admission),artifactDigest:a.artifactDigest,claimDigest:a.claimDigest,status,
      checkedAt:status==='unresolved'?null:opts.checkedAt??75,verificationDigest:status==='unresolved'?null:opts.verificationDigest??h(label+' existing exact check'),
      contextDigest:status==='unresolved'?null:opts.contextDigest??verificationContexts[0]};
    if(opts.verdict)opts.verdict(v);
    const verdict=sign('verdict',v);
    const e={admissionDigest:factDigest(admission),verdictDigest:factDigest(verdict),effectDigest:opts.effectDigest===undefined?h('canonical mathematical effect'):opts.effectDigest,
      relationship:opts.relationship??'established',claimant:opts.claimant??'eligible',witnessDigest:h(label+' independent effect witness')};
    if(opts.effect)opts.effect(e);
    const out={admission,verdict,effect:sign('effect',e)};
    if(opts.withdrawnAt!==undefined){
      const w={admissionDigest:factDigest(admission),actorId:a.actorId,withdrawnAt:opts.withdrawnAt,witnessDigest:h(label+' withdrawal witness')};
      if(opts.withdrawal)opts.withdrawal(w);
      out.withdrawal=sign('withdrawal',w);
    }
    return out;
  }
  function input(entries,mutate){
    const b={repositoryId,scopeDigest,clockDomainDigest,through,scheduleDigest:factDigest(schedule),channels:channels.map(channel=>({channel,through,witnessDigest:h('complete source '+channel),complete:true})),
      members:sorted(entries.map(priorityEntryDigest)),complete:true};
    if(mutate)mutate(b);
    const cut=sign('cut',b);
    return {priorityInput:{entries,cut,schedule},priorityConfig:{...config,expectedCutDigest:factDigest(cut)}};
  }
  const review=(entries,mutate)=>{const a=input(entries,mutate);return resolveSubmissionPriority(a.priorityInput,a.priorityConfig);};
  function shorteningReview(items,{anchorChars=1000,bestPriorChars=anchorChars,anchorArtifactDigest=h('opening proof bytes'),priorArtifactDigest=bestPriorChars===anchorChars?anchorArtifactDigest:h('prior shortest proof bytes'),frontierChange,measurementChange,cutChange}={}){
    const entries=items.map(x=>entry(x)),census=input(entries,cutChange),pr=resolveSubmissionPriority(census.priorityInput,census.priorityConfig);
    const f={scopeDigest,targetId,claimDigest,policyDigest:factDigest(policy),metricDigest,anchorArtifactDigest,anchorChars,bestPriorArtifactDigest:priorArtifactDigest,
      bestPriorChars,through:20,completeHistory:true,coverageDigest:h('complete prior exact proof history')};
    if(frontierChange)frontierChange(f);
    const frontier=sign('e01:frontier',f);
    const measurements=pr.decisions.filter(x=>x.status==='priority-selected').map(x=>{
      const idx=entries.findIndex(e=>factDigest(e.admission)===x.selection.admissionDigests[0]),item=items[idx];
      const m={effectDigest:x.effectDigest,selectionDigest:shorteningSelectionDigest(pr,x),artifactDigest:x.selection.artifactDigest,claimDigest:x.selection.claimDigest,
        metricDigest,normalizedChars:item.chars,frontierDigest:factDigest(frontier),verificationDigest:x.selection.verificationDigests[0],
        assurancePreserved:true,practicalBenefitVerified:true,comparisonWitnessDigest:h('fixture comparable length and benefit '+item.label)};
      if(measurementChange)measurementChange(m,item);
      return sign('e01:measurement',m);
    });
    return evaluateProofShortening({...census,policy,frontier,measurements},{trust,asOf,expectedPolicyDigest:factDigest(policy),expectedFrontierDigest:factDigest(frontier)});
  }
  return {entry,review,input,sign,trust,config,verificationContexts,old,next,policy,claimDigest,targetId,shorteningReview};
}
