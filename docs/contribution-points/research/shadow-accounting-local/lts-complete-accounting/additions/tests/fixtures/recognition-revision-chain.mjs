// Fixture-only demo of the patched native processor plus read-only accounting.
// No remote requests, no protected evidence, no database writes outside scratch.
import { generateKeyPairSync } from 'node:crypto';
import { mkdtempSync, rmSync, readFileSync } from 'node:fs';
import { join } from 'node:path';
import { tmpdir } from 'node:os';
import { ROUTES } from '../../lib/recognition/expansion/routes.mjs';
import { RecognitionProcessor, processingPageDigest, signProcessingPermit, signReviewPermit } from '../../lib/recognition/processing/processor.mjs';
import { EXPANSION_ADDRESS } from '../../lib/recognition/expansion/durable.mjs';
import { reconcileExpansionStore } from '../../lib/recognition/expansion/accounting.mjs';
import { world, makePacket, cutFor, h } from './recognition-expansion-fixtures.mjs';
import { canonical, factDigest, hash, signFact, sha256 } from '../../lib/recognition/expansion/wire.mjs';
import { packetDigest } from '../../lib/recognition/expansion/evaluator.mjs';
import { prepareExpansionRevision } from '../../lib/recognition/expansion/revision-chain.mjs';
import { pathToFileURL } from 'node:url';
export function revisionFixture(){
const mode='first';
if(!['all','first','correction','exceptional','second','third','empty','late-alias','native-opening','native-successor'].includes(mode))throw new Error('unknown fixture mode');
const prior=[];
const ordinal=40; if(!Number.isSafeInteger(ordinal)||ordinal<20||ordinal>80)throw new Error('invalid fixture admission ordinal');
const w=mode.startsWith('native-')?world({domains:world().domains.map(d=>({...d,targetId:'fixture-interval-cover'}))}):world();
const categories=mode==='native-opening'?Object.keys(ROUTES).filter(id=>id!=='E01'&&id!=='F10'):mode==='native-successor'?['F10']:mode==='all'||mode==='empty'?Object.keys(ROUTES):mode==='third'?[Object.keys(ROUTES)[2]]:['second','late-alias','native-opening','native-successor'].includes(mode)?[Object.keys(ROUTES)[1]]:[Object.keys(ROUTES)[0]];
const packets=categories.map(category=>makePacket(w,category,{eventOrdinal:ordinal,...(mode.startsWith('native-')?{beneficiaries:['github:18446744073709551614','github:18446744073709551615'],outcome:o=>{o.observedActors=['github:18446744073709551614'];}}:{}),
  ...(mode==='correction'?{beneficiaries:['github:101'],identity:i=>{i.ownershipWitnessDigest='a'.repeat(64);}}:{}),
  count:3,
  ...(mode==='empty'?{accountingDisposition:'incomplete'}:{}),
  ...(mode==='late-alias'?{achievementDigest:makePacket(w,Object.keys(ROUTES)[0]).comparison.body.achievementDigest}:{})
}));
const prefix='fixture:expansion:',stream=prefix+'demo',generation=prefix+'g1';
const records=packets.map((evidence,i)=>({kind:'expansion',locator:prefix+'source-'+i,revision:'v1',evidence}));
const manifest={stream,generation,lane:'prospective',first:1,last:records.length,pages:[[1,records.length,processingPageDigest(records)]]};
const capacityKeys=generateKeyPairSync('ed25519'),issuer=prefix+'capacity';
const dir=mkdtempSync(join(tmpdir(),'lts-expansion-demo-')),path=join(dir,'receipt.sqlite');
let processor;
try{
  const {trust,...expansion}=w.config;
  processor=new RecognitionProcessor(path,{manifests:[manifest],evaluationTrust:trust,capacity:{issuer,publicKey:capacityKeys.publicKey,observe:()=>true},expansion});
  const request={stream,generation,first:1,records};
  const permit=signProcessingPermit(issuer,processor.permitBinding(request,{reservation:prefix+'capture',expiresAtMs:Date.now()+10000}),capacityKeys.privateKey);
  const capture=processor.processBatch({...request,permit});
  if(capture.state!=='complete'||capture.captured!==packets.length||capture.decisions.some(r=>r.valuation!==null))throw new Error('incomplete durable capture');
  const reviewPermit=signReviewPermit(issuer,processor.reviewBinding(EXPANSION_ADDRESS,{reservation:prefix+'review',expiresAtMs:Date.now()+10000}),capacityKeys.privateKey);
  const cut=cutFor(w,packets,{prior,mutate:b=>b.processorCutDigest=reviewPermit.body.cutDigest});
  const review=processor.reviewExpansionCut({permit:reviewPermit,cut});
  if(review.state!=='complete')throw new Error('complete cut held: '+review.state);
  const audit=reconcileExpansionStore({path,manifests:[manifest],config:w.config,cut,expectedReview:review,includeJournalInput:true});
  if(audit.status!=='reconciled-nonposting'||!audit.journalInput)throw new Error('accounting mismatch: '+JSON.stringify(audit));
  return {w,originalPacket:packets[0],originalCut:cut,bundle:audit.journalInput,original:review.decisions.find(r=>r.valuation).valuation};
}finally{processor?.close();rmSync(dir,{recursive:true,force:true});}

}
const motion=(event,vd,parent)=>sha256('['+["automated-shadow-v1",event,vd,parent].map(x=>JSON.stringify(x)).join(', ')+']');
export function revisionSeries(){
 const f=revisionFixture(),{w,originalPacket,originalCut,original}=f;
 const grants={};function signed(kind,body){if(!grants[kind]){const k=generateKeyPairSync('ed25519'),issuer='fixture:'+kind;grants[kind]={k,issuer};w.config.trust.set(issuer,{kind,publicKey:k.publicKey,validFrom:1,validThrough:100,revokedAt:null});}const {k,issuer}=grants[kind];return signFact(issuer,kind,body,k.privateKey);}
 const originalVD=hash(original),originalMovement=motion('fixture:overlap-'+originalVD,originalVD,null),o=originalPacket.outcome.body;
 let current=original,parent=originalMovement;
 function build({count=2,beneficiaries=['github:101','github:202'],reverse=false,patchHead={},patchDecision={},packet={},invalidationPatch={},currentOverride=null}={}){
  const head=signed('revision-head',{mode:'synthetic-shadow-only',workId:original.workId,originalMovementDigest:originalMovement,previousMovementDigest:parent,originalValuationDigest:originalVD,previousValuationDigest:hash(current),sourceCutDigest:factDigest(originalCut),complete:true,earned:false,...patchHead});
  const replacementPacket=reverse?null:makePacket(w,'A02',{count,beneficiaries,...packet});
  const replacementCut=replacementPacket?cutFor(w,[replacementPacket]):null;
  const invalidation=reverse?signed('revision-invalidity',{originalPacketDigest:packetDigest(originalPacket),artifactDigest:o.candidateArtifactDigest,claimDigest:o.claimDigest,achievementDigest:original.achievementDigest,invalidityEvidenceDigest:h('independently verified invalidity'),conclusion:'verified-original-effect-invalid',...invalidationPatch}):null;
  const decision=signed('revision-decision',{headDigest:factDigest(head),originalPacketDigest:packetDigest(originalPacket),originalArtifactDigest:o.candidateArtifactDigest,claimDigest:o.claimDigest,eventOrdinal:o.eventOrdinal,disposition:reverse?'reverse-invalid-effect':'correct-verified-value',replacementPacketDigest:replacementPacket?packetDigest(replacementPacket):null,invalidationDigest:invalidation?factDigest(invalidation):null,reasonDigest:h('verified correction '+parent),...patchDecision});
  return prepareExpansionRevision({originalPacket,originalCut,current:currentOverride??current,head,decision,replacementPacket,replacementCut,invalidation},w.config);
 }
 function advance(opts){const r=build(opts);if(r.status!=='prepared-nonposting-revision')throw new Error(JSON.stringify(r));const event='fixture:revision-'+r.valuationDigest;const movement=motion(event,r.valuationDigest,parent);const result={...r,event,movement,previous:parent};parent=movement;current=JSON.parse(r.payload);return result;}
 return {...f,build,advance,originalVD,originalMovement};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const f=revisionSeries(),revisions=[f.advance({count:2}),f.advance({count:2,beneficiaries:['github:101']}),f.advance({count:3,beneficiaries:['github:101']}),f.advance({reverse:true})];
 console.log(JSON.stringify({bundle:f.bundle,original:f.original,originalVD:f.originalVD,originalMovement:f.originalMovement,revisions}));
}
