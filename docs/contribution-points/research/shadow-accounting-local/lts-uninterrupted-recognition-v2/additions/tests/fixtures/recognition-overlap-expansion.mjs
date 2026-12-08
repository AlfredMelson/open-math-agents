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
import { world, makePacket, cutFor } from './recognition-expansion-fixtures.mjs';
const mode=process.argv[2]??'all';
if(!['all','first','correction','exceptional','second','third','empty','late-alias','native-opening','native-successor'].includes(mode))throw new Error('unknown fixture mode');
const prior=process.argv[3]?JSON.parse(readFileSync(process.argv[3],'utf8')):[];
const ordinal=Number(process.argv[4]??40); if(!Number.isSafeInteger(ordinal)||ordinal<20||ordinal>80)throw new Error('invalid fixture admission ordinal');
const w=mode.startsWith('native-')?world({domains:world().domains.map(d=>({...d,targetId:'fixture-interval-cover'}))}):world();
const categories=mode==='native-opening'?Object.keys(ROUTES).filter(id=>id!=='E01'&&id!=='F10'):mode==='native-successor'?['F10']:mode==='all'||mode==='empty'?Object.keys(ROUTES):mode==='third'?[Object.keys(ROUTES)[2]]:['second','late-alias','native-opening','native-successor'].includes(mode)?[Object.keys(ROUTES)[1]]:[Object.keys(ROUTES)[0]];
const packets=categories.map(category=>makePacket(w,category,{eventOrdinal:ordinal,...(mode.startsWith('native-')?{beneficiaries:['github:18446744073709551614','github:18446744073709551615'],outcome:o=>{o.observedActors=['github:18446744073709551614'];}}:{}),
  ...(mode==='correction'?{beneficiaries:['github:101'],identity:i=>{i.ownershipWitnessDigest='a'.repeat(64);}}:{}),
  ...(mode==='exceptional'?{count:5}:{}),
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
  console.log(JSON.stringify(audit.journalInput));
}finally{processor?.close();rmSync(dir,{recursive:true,force:true});}
