import { generateKeyPairSync } from 'node:crypto';
import { pathToFileURL } from 'node:url';
import { factDigest,hash,sha256,signFact } from '../../lib/recognition/expansion/wire.mjs';
import { resolveSubmissionPriority } from '../../lib/recognition/expansion/submission-priority.mjs';
import { E01_KINDS,shorteningSelectionDigest } from '../../lib/recognition/expansion/proof-shortening.mjs';
import { MARGINAL_KIND,prepareMarginalJournal } from '../../lib/recognition/expansion/marginal-shortening-journal.mjs';
import { priorityWorld,h } from './recognition-submission-priority-fixtures.mjs';
export function marginalFixture(lengths=[800,600],{anchor=1000,prior=anchor,rate=null,mutate,beneficiaries=['github:101','github:202']}={}){
  const w=priorityWorld({shortening:true,rate}),scopeDigest=w.config.scopeDigest;
  const items=lengths.map((chars,i)=>({label:'shortening '+i,effectDigest:h('shortening effect '+i),artifactDigest:h('shortening bytes '+i),chars,from:30+i*3,checkedAt:75-i,channel:['github-pr','registered-branch','site-receipt'][i%3]}));
  const entries=items.map(x=>w.entry(x));
  // The competing alias arrives later but checks earlier. No extra pool.
  entries.push(w.entry({...items[0],label:'late alias',actorId:'github:999',from:31,checkedAt:32,channel:'site-receipt'}));
  const input=w.input(entries.toReversed()),pr=resolveSubmissionPriority(input.priorityInput,input.priorityConfig);
  const frontier=w.sign('e01:frontier',{scopeDigest,targetId:w.targetId,claimDigest:w.claimDigest,policyDigest:factDigest(w.policy),metricDigest:w.policy.body.metricDigest,
    anchorArtifactDigest:h('original proof'),anchorChars:anchor,bestPriorArtifactDigest:h(prior===anchor?'original proof':'prior proof'),bestPriorChars:prior,through:20,completeHistory:true,coverageDigest:h('retained complete history')});
  const keys=generateKeyPairSync('ed25519'),issuer='fixture:marginal-ownership';w.trust.set(issuer,{kind:MARGINAL_KIND,publicKey:keys.publicKey,validFrom:1,validThrough:1000,revokedAt:null});
  const owner=body=>signFact(issuer,MARGINAL_KIND,body,keys.privateKey);
  const measurements=[],ownership=[];
  for(const d of pr.decisions.filter(x=>x.status==='priority-selected')){
    const item=items.find(i=>i.effectDigest===d.effectDigest),s=d.selection,selectionDigest=shorteningSelectionDigest(pr,d);
    measurements.push(w.sign('e01:measurement',{effectDigest:d.effectDigest,selectionDigest,artifactDigest:s.artifactDigest,claimDigest:s.claimDigest,metricDigest:w.policy.body.metricDigest,
      normalizedChars:item.chars,frontierDigest:factDigest(frontier),verificationDigest:s.verificationDigests[0],assurancePreserved:true,practicalBenefitVerified:true,comparisonWitnessDigest:h('compared '+item.label)}));
    ownership.push(owner({effectDigest:d.effectDigest,selectionDigest,beneficiaries,ownership:beneficiaries.length===1?'sole':'joint-equal-complete',witnessDigest:h('verified ownership '+item.label)}));
  }
  const packet={...input,policy:w.policy,frontier,measurements,ownership},config={trust:w.trust,asOf:w.config.asOf,expectedPolicyDigest:factDigest(w.policy),expectedFrontierDigest:factDigest(frontier)};
  if(mutate)mutate(packet,{w,owner,config});
  return {packet,config,result:prepareMarginalJournal(packet,config)};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const lengths=process.argv[2]?JSON.parse(process.argv[2]):[800,600];
  if(process.argv[3]){const w=await marginalUnifiedFixture(lengths,process.argv[3]);if(w.unified.status!=='prepared-unified-shadow-cut')throw new Error(JSON.stringify(w.unified));console.log(JSON.stringify({marginal:w.marginal,unified:w.unified}));}
  else{const w=marginalFixture(lengths);if(w.result.status!=='prepared-marginal-shadow-cut')throw new Error(JSON.stringify(w.result));console.log(JSON.stringify(w.result));}
}

export async function marginalUnifiedFixture(lengths,expansionCutDigest){
  const w=marginalFixture(lengths),doc=JSON.parse(w.result.wire),{trust,asOf}=w.config;
  const keys=generateKeyPairSync('ed25519'),issuer='fixture:marginal-unified-custody';
  trust.set(issuer,{kind:'unified-shadow-census',publicKey:keys.publicKey,validFrom:1,validThrough:1000,revokedAt:null});
  const bindings=doc.rows.filter(r=>r.valuation).map(r=>({workId:r.valuation.workId,purposeId:r.valuation.purposeId,valuationDigest:r.valuationDigest,
    accountingDigest:r.accountingDigest,policyDigest:r.valuation.policyDigest,effectDigest:r.effectDigest,units:r.valuation.newUnits,sourceDigest:r.sourceDigest,
    priorityCutDigest:doc.priorityCutDigest,selection:r.selection}));
  const census=signFact(issuer,'unified-shadow-census',{mode:'synthetic-shadow-only',expansionCutDigest,marginalCutDigest:w.result.digest,
    members:bindings.map(r=>hash(['lts.unified.member.v1',r])).sort(),complete:true},keys.privateKey);
  const {prepareUnifiedCut}=await import('../../lib/recognition/expansion/unified-cut.mjs');
  const input={expansionCutDigest,bindings,priorities:[{input:w.packet.priorityInput,config:w.packet.priorityConfig}],census,marginal:{input:w.packet,config:w.config}};
  const config={trust,asOf,expectedCensusDigest:factDigest(census)};
  return {marginal:w.result,unified:prepareUnifiedCut(input,config),input,config};
}
