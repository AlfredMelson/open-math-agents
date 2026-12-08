import { generateKeyPairSync } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { factDigest,hash,signFact } from '../../lib/recognition/expansion/wire.mjs';
import { authenticateReplayReview,HEAD,REVIEW } from '../../lib/recognition/expansion/e01-replay-attestations.mjs';
// Independently scoped fixture keys, never production authority.
export function world(head,invalidations,originalIssuers=[],alias=false){
  const a=generateKeyPairSync('ed25519'),b=alias?a:generateKeyPairSync('ed25519');
  const grant=(kind,k)=>({kind,publicKey:k.publicKey,validFrom:1,validThrough:1000,revokedAt:null});
  const trust=new Map([['fixture:e01-replay-custodian',grant(HEAD,a)],['fixture:e01-replay-reviewer',grant(REVIEW,b)]]);
  const custody=signFact('fixture:e01-replay-custodian',HEAD,head,a.privateKey);
  const body={mode:'synthetic-shadow-only',custodyDigest:factDigest(custody),disposition:'exclude-candidates-replay-entire-scope',invalidations,complete:true,retainedMeasurementsValid:true,openingFrontierUnchanged:true,earned:false};
  const review=signFact('fixture:e01-replay-reviewer',REVIEW,body,b.privateKey);
  const config={trust,asOf:100,expectedHeadDigest:hash(head),expectedCustodyDigest:factDigest(custody),expectedReviewDigest:factDigest(review),originalIssuers};
  return {custody,review,config,resign(body){this.review=signFact(review.issuer,REVIEW,body,b.privateKey);config.expectedReviewDigest=factDigest(this.review);}};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const request=JSON.parse(readFileSync(process.argv[2],'utf8'));
  const {custody,review,config}=world(request.head,request.invalidations,request.originalIssuers);
  if(!authenticateReplayReview(custody,review,config))throw new Error('E01 replay fixture authority not verified');
  console.log(JSON.stringify({custody,review}));
}
