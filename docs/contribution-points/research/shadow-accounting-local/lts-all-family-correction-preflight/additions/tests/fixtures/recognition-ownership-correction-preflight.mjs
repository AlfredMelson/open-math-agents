// Fixture-only synthetic authorities; no owner-supplied values, production
// credentials or source of real ownership claims. Never used to issue points.
import { generateKeyPairSync } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { canonical, factDigest, hash, sha256, signFact } from '../../lib/recognition/expansion/wire.mjs';
import { PURPOSES,prepareOwnershipCorrection } from '../../lib/recognition/expansion/ownership-correction-preflight.mjs';
export function opening(p=PURPOSES[0],n=301){
  const modern=p===PURPOSES[0]||p===PURPOSES[3],w=(modern?(p===PURPOSES[0]?'expanded:':'e01m:'):(p===PURPOSES[1]?'mathematical:':'e02:'))+hash(['work',p]);
  const actor='github:101', effectDigest=hash(['effect',p]), units=[hash(['unit',p])],policyDigest=hash(['policy',p]);
  const v={policyId:'fixture',policyRevision:'fixture-v1',policyDigest,ruleId:'fixture',workId:w,purposeId:p,band:'fixture',amountMinor:n,evidenceDigest:hash(['original',p]),...(modern?{achievementDigest:effectDigest,newUnits:units}:{}),allocations:[{beneficiaryId:actor,entitlementId:modern?hash(['lts.expansion.entitlement.v1',w,actor]):sha256(JSON.stringify([w,p,actor])),minor:n}]};
  const originalWire=modern?canonical(v):JSON.stringify(v),originalValuationDigest=sha256(originalWire),originalMovementDigest=hash(['movement',p]);
  return {head:{schema:'lts.recognition.ownership-opening.v1',mode:'synthetic-shadow-only',workId:w,purposeId:p,effectDigest,policyDigest,sourceDigest:hash(['source',p]),sourceCutDigest:hash('cut'),originalMovementDigest,previousMovementDigest:originalMovementDigest,originalValuationDigest,previousValuationDigest:originalValuationDigest,units,complete:true,earned:false},originalWire};
}
export function world(item,beneficiaries=['github:303','github:404'],alias=false){
  const k1=generateKeyPairSync('ed25519'),k2=alias?k1:generateKeyPairSync('ed25519');
  const grant=(kind,k)=>({kind,publicKey:k.publicKey,validFrom:1,validThrough:1000,revokedAt:null});
  const trust=new Map([['fixture:correction-head',grant('all-family-ownership-head',k1)],['fixture:correction-review',grant('all-family-ownership-review',k2)]]);
  const custody=signFact('fixture:correction-head','all-family-ownership-head',item.head,k1.privateKey);
  const reviewBody={mode:'synthetic-shadow-only',headDigest:factDigest(custody),disposition:'correct-ownership-only',beneficiaries,witnessDigest:hash(['synthetic ownership witness',item.head.workId,beneficiaries]),complete:true,earned:false};
  const review=signFact('fixture:correction-review','all-family-ownership-review',reviewBody,k2.privateKey);
  const input={...item,custody,review},config={trust,asOf:100,expectedHeadDigest:hash(item.head),expectedCustodyDigest:factDigest(custody),expectedReviewDigest:factDigest(review)};
  return {input,config,resign(body){input.review=signFact(review.issuer,review.kind,body,k2.privateKey);config.expectedReviewDigest=factDigest(input.review);}};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const data=JSON.parse(readFileSync(process.argv[2],'utf8'));
  const rows=data.map(({head,originalWire,beneficiaries})=>{const {input,config}=world({head,originalWire},beneficiaries);return {custody:input.custody,review:input.review,result:prepareOwnershipCorrection(input,config)};});
  console.log(JSON.stringify(rows));
}
