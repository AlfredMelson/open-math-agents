// Fixture-only admission chain with one stable signed authority set. The earlier
// result in the next cut is still unchecked at the opening watermark.
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { priorityWorld,h } from './recognition-submission-priority-fixtures.mjs';
import { factDigest, sorted } from '../../lib/recognition/expansion/wire.mjs';
import { priorityEntryDigest } from '../../lib/recognition/expansion/submission-priority.mjs';
import { pinPriority,prepareOverlapCut } from '../../lib/recognition/expansion/overlap-priority.mjs';
function worldFor(policyDigest,clock){
 const w=priorityWorld({policyDigestOverride:policyDigest,asOf:100,through:50});
 const clockDomainDigest=clock?.clockDomainDigest??w.config.clockDomainDigest;
 const schedule=w.sign('schedule',{clockDomainDigest,intervals:[{from:clock?.effectiveFrom??20,before:clock?.effectiveBefore??101,policyDigest}]});
 const config={...w.config,clockDomainDigest,expectedScheduleDigest:factDigest(schedule)};
 return {...w,config,schedule,entry:opts=>w.entry({...opts,admission:a=>{a.clockDomainDigest=clockDomainDigest;opts.admission?.(a);}})};
}
const withFrontier=(w,entries,through)=>{
 const {repositoryId,scopeDigest,clockDomainDigest,channels}=w.config;
 const cut=w.sign('cut',{repositoryId,scopeDigest,clockDomainDigest,through,scheduleDigest:factDigest(w.schedule),
  channels:channels.map(channel=>({channel,through,witnessDigest:h('complete source '+channel),complete:true})),members:sorted(entries.map(priorityEntryDigest)),complete:true});
 return {input:{entries,cut,schedule:w.schedule},config:{...w.config,expectedCutDigest:factDigest(cut)}};
};
export function overlapFixture(descriptors,expansionDigests,{openingOtherEntries=[],marginalCutDigest=null,mutate=null,clock=null}={}){
 const [first,second,third]=descriptors;
 if(first.policyDigest!==second.policyDigest||(third&&third.policyDigest!==first.policyDigest))throw new Error('one expansion policy required');
 const w=worldFor(first.policyDigest,clock);
 const entry=(d,extra={})=>w.entry({label:d.workId,effectDigest:d.effectDigest,artifactDigest:d.artifactDigest,claimDigest:d.claimDigest,targetId:d.targetId,actorId:d.actorId,from:d.ordinal,verificationDigest:d.verificationDigest,checkedAt:90,...extra});
 const a=entry(first),b=entry(second,{verification:'unresolved'}),later=entry(second,{label:'later equivalent second',actorId:'github:999',from:second.ordinal+2,checkedAt:second.ordinal+3,verificationDigest:h('later equivalent verdict'),channel:'site-receipt'});
 const opening=withFrontier(w,[a,b,later],50);const p1=pinPriority(opening.input,opening.config);
 const c1=prepareOverlapCut({expansionCutDigest:expansionDigests[0],pin:p1,descriptors:[first],openingOtherEntries,marginalCutDigest});
 if(c1.status!=='prepared-overlap-cut')throw new Error(JSON.stringify(c1));
 let nextEntries=[a,entry(second),later]; if(mutate)nextEntries=mutate(nextEntries,{w,entry,a,b,later})??nextEntries;
 const next=withFrontier(w,nextEntries,70);const p2=pinPriority(next.input,next.config,{...opening,pinDigest:p1.digest},[{effectDigest:first.effectDigest,selection:p1.body.decisions.find(x=>x.effectDigest===first.effectDigest).selection}]);
 const reserved=JSON.parse(c1.wire).entries;
 const c2=prepareOverlapCut({expansionCutDigest:expansionDigests[1],pin:p2,descriptors:[second],reserved});
 const result={opening,next,pins:[p1,p2],cuts:[c1,c2],reserved};
 if(third&&c2.status==='prepared-overlap-cut'){
  const last=withFrontier(w,[...nextEntries,entry(third)],85),all=[...reserved,...JSON.parse(c2.wire).entries];
  const booked=all.filter(x=>x.purposeId==='expanded-recognition-shadow').map(x=>({effectDigest:x.effectDigest,selection:x.selection}));
  const p3=pinPriority(last.input,last.config,{...next,pinDigest:p2.digest,parentPriorityDigest:p1.digest},booked);
  result.pins.push(p3);result.cuts.push(prepareOverlapCut({expansionCutDigest:expansionDigests[2],pin:p3,descriptors:[third],reserved:all}));result.last=last;
 }
 return result;
}
export function nativeOverlapFixture(firstDescriptors,secondDescriptor,expansionDigests,{openingOtherEntries=[],marginalCutDigest=null,clock=null}={}){
 const first=firstDescriptors[0],second=secondDescriptor;
 if(!first||[...firstDescriptors,second].some(d=>d.policyDigest!==first.policyDigest))throw new Error('one expansion policy required');
 const w=worldFor(first.policyDigest,clock);
 const entry=(d,extra={})=>w.entry({label:d.workId,effectDigest:d.effectDigest,artifactDigest:d.artifactDigest,claimDigest:d.claimDigest,targetId:d.targetId,actorId:d.actorId,from:d.ordinal,verificationDigest:d.verificationDigest,checkedAt:90,...extra});
 const a=firstDescriptors.map(d=>entry(d)),b=entry(second,{verification:'unresolved'}),later=entry(second,{label:'later equivalent second',actorId:'github:999',from:second.ordinal+2,checkedAt:second.ordinal+3,verificationDigest:h('later equivalent verdict'),channel:'site-receipt'});
 const opening=withFrontier(w,[...a,b,later],50),p1=pinPriority(opening.input,opening.config);
 const c1=prepareOverlapCut({expansionCutDigest:expansionDigests[0],pin:p1,descriptors:firstDescriptors,openingOtherEntries,marginalCutDigest});
 if(c1.status!=='prepared-overlap-cut')throw new Error(JSON.stringify(c1));
 const next=withFrontier(w,[...a,entry(second),later],70),reserved=JSON.parse(c1.wire).entries;
 const booked=reserved.filter(x=>x.purposeId==='expanded-recognition-shadow').map(x=>({effectDigest:x.effectDigest,selection:x.selection}));
 const p2=pinPriority(next.input,next.config,{...opening,pinDigest:p1.digest},booked);
 const c2=prepareOverlapCut({expansionCutDigest:expansionDigests[1],pin:p2,descriptors:[second],reserved});
 return {pins:[p1,p2],cuts:[c1,c2]};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const x=JSON.parse(readFileSync(process.argv[2],'utf8'));const result=x.firstDescriptors?nativeOverlapFixture(x.firstDescriptors,x.secondDescriptor,x.expansionDigests,x.options??{}):overlapFixture(x.descriptors,x.expansionDigests,x.options??{});
 console.log(JSON.stringify({pins:result.pins,cuts:result.cuts}));
}
