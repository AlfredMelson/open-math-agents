// Fixture-only synthetic authority, never a production admission adapter.
import { generateKeyPairSync } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { factDigest,hash,sha256,signFact,sorted } from '../../lib/recognition/expansion/wire.mjs';
import { priorityEntryDigest,resolveSubmissionPriority,SUBMISSION_CHANNELS } from '../../lib/recognition/expansion/submission-priority.mjs';
import { MIXED_KIND,prepareUnifiedCut } from '../../lib/recognition/expansion/unified-cut.mjs';
const h=x=>sha256(String(x));
export function mixedFixture(descriptors,{expansionCutDigest=h('fixture expansion cut'),mutatePriority,mutateBindings,mutateCensus}={}){
  const trust=new Map(),asOf=1000,signers=new Map();
  function signer(issuer,kind){const keys=generateKeyPairSync('ed25519');trust.set(issuer,{kind,publicKey:keys.publicKey,validFrom:1,validThrough:asOf,revokedAt:null});
    const sign=body=>signFact(issuer,kind,body,keys.privateKey);signers.set(issuer,sign);return sign;}
  const signCensus=signer('fixture:unified-custody',MIXED_KIND);
  const priorities=[],bindings=[];
  const groups=new Map();
  for(const d of descriptors){const g=groups.get(d.policyDigest)??[];g.push(d);groups.set(d.policyDigest,g);}
  let groupIndex=0;
  for(const [policyDigest,group] of groups){
    const prefix=`fixture:unified-${groupIndex++}:`,channels=[...SUBMISSION_CHANNELS];
    const signSchedule=signer(prefix+'schedule','priority-policy-schedule'),signCut=signer(prefix+'cut','priority-source-cut');
    const signVerdict=signer(prefix+'verdict','priority-verdict'),signEffect=signer(prefix+'effect','priority-semantic-effect');
    const admissions=new Map(channels.map(c=>[c,signer(prefix+'admission-'+c,'priority-admission:'+c)]));
    const scopeDigest=h(prefix+'scope'),clockDomainDigest=h(prefix+'clock'),repositoryId=1471973920,through=500;
    const schedule=signSchedule({clockDomainDigest,intervals:[{from:1,before:1001,policyDigest}]});
    function entry(d,alias=false){
      const channel=alias?'site-receipt':d.channel??'github-pr',ordinal=d.ordinal+Number(alias);
      const a=admissions.get(channel)({repositoryId,scopeDigest,channel,sourceId:`fixture/${d.valuationDigest}/${alias?'alias':'original'}`,
        revisionDigest:h(d.artifactDigest+':revision'),artifactDigest:d.artifactDigest,claimDigest:d.claimDigest,targetId:d.targetId,
        actorId:alias?'github:999':d.actorId,clockDomainDigest,admittedFrom:ordinal,admittedThrough:ordinal,witnessDigest:h(d.valuationDigest+':admission:'+alias),live:true});
      const v=signVerdict({admissionDigest:factDigest(a),artifactDigest:d.artifactDigest,claimDigest:d.claimDigest,status:'verified',
        checkedAt:alias?ordinal+1:600,verificationDigest:alias?h(d.valuationDigest+':alias-check'):d.verificationDigest});
      const e=signEffect({admissionDigest:factDigest(a),verdictDigest:factDigest(v),effectDigest:d.effectDigest,relationship:'established',claimant:'eligible',witnessDigest:h(d.valuationDigest+':effect:'+alias)});
      return {admission:a,verdict:v,effect:e};
    }
    let entries=group.flatMap((d,i)=>[entry(d),...(i===0?[entry(d,true)]:[])]);
    if(mutatePriority)entries=mutatePriority(entries,{group,signCut,signSchedule,signVerdict,signEffect,admissions})??entries;
    const cut=signCut({repositoryId,scopeDigest,clockDomainDigest,through,scheduleDigest:factDigest(schedule),channels:channels.map(channel=>({channel,through,witnessDigest:h(prefix+channel),complete:true})),members:sorted(entries.map(priorityEntryDigest)),complete:true});
    const config={trust,asOf,repositoryId,scopeDigest,clockDomainDigest,channels,expectedCutDigest:factDigest(cut),expectedScheduleDigest:factDigest(schedule)};
    const input={entries,cut,schedule};priorities.push({input,config});
    const result=resolveSubmissionPriority(input,config);
    for(const d of group){const decision=result.decisions?.find(x=>x.effectDigest===d.effectDigest);if(!decision?.selection)continue;
      bindings.push(Object.fromEntries(['workId','purposeId','valuationDigest','accountingDigest','policyDigest','effectDigest','units','sourceDigest'].map(k=>[k,d[k]]).concat([['priorityCutDigest',result.cutDigest],['selection',decision.selection]])));}
  }
  if(mutateBindings)mutateBindings(bindings);
  const body={mode:'synthetic-shadow-only',expansionCutDigest,marginalCutDigest:null,members:bindings.map(r=>hash(['lts.unified.member.v1',r])).sort(),complete:true};
  if(mutateCensus)mutateCensus(body);
  const census=signCensus(body),input={expansionCutDigest,bindings,priorities,census},config={trust,asOf,expectedCensusDigest:factDigest(census)};
  return {input,config,signCensus,signers,result:prepareUnifiedCut(input,config)};
}
export function descriptor(i=0,changes={}){
  const id='fixture '+i;
  return {workId:'expanded:'+h(id+' work'),purposeId:'expanded-recognition-shadow',valuationDigest:h(id+' valuation'),accountingDigest:h(id+' accounting'),
    policyDigest:h('fixture policy'),effectDigest:h(id+' achievement'),units:[h(id+' unit')],sourceDigest:h(id+' source'),artifactDigest:h(id+' artifact'),claimDigest:h(id+' claim'),
    targetId:'fixture-interval-cover',actorId:'github:101',ordinal:30+i,verificationDigest:h(id+' check'),channel:SUBMISSION_CHANNELS[i%3],...changes};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const input=JSON.parse(readFileSync(process.argv[2],'utf8'));
  const result=mixedFixture(input.descriptors,{expansionCutDigest:input.expansionCutDigest}).result;
  if(result.status!=='prepared-unified-shadow-cut')throw new Error(JSON.stringify(result));
  console.log(JSON.stringify(result));
}
