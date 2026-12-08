// Fixture-only signature boundary. No scoring, posting or production trust.
import { canonical,digest,factDigest,hash,independent,shape,trusted } from './wire.mjs';
export const HEAD='e01-replay-scope-head', REVIEW='e01-replay-invalidation-review';
export function authenticateReplayReview(custody,review,config){
  try {
    const {trust,asOf,expectedHeadDigest,expectedCustodyDigest,expectedReviewDigest,originalIssuers}=config;
    if(!trusted(custody,HEAD,trust,asOf)||!trusted(review,REVIEW,trust,asOf)||!independent([custody,review],trust))return false;
    if(!Array.isArray(originalIssuers)||originalIssuers.includes(custody.issuer)||originalIssuers.includes(review.issuer))return false;
    const h=custody.body,r=review.body;
    if(!shape(h,['mode','activeCut','journalDigest','snapshotDigest','marginalCutDigest','scopeDigest','complete','earned'])||
       h.mode!=='synthetic-shadow-only'||h.complete!==true||h.earned!==false||
       !['activeCut','journalDigest','snapshotDigest','marginalCutDigest','scopeDigest'].every(k=>digest(h[k]))||
       hash(h)!==expectedHeadDigest||factDigest(custody)!==expectedCustodyDigest||factDigest(review)!==expectedReviewDigest)return false;
    if(!shape(r,['mode','custodyDigest','disposition','invalidations','complete','retainedMeasurementsValid','openingFrontierUnchanged','earned'])||
       r.mode!==h.mode||r.custodyDigest!==factDigest(custody)||r.disposition!=='exclude-candidates-replay-entire-scope'||
       r.complete!==true||r.retainedMeasurementsValid!==true||r.openingFrontierUnchanged!==true||r.earned!==false||
       !Array.isArray(r.invalidations)||r.invalidations.length<1||r.invalidations.length>128)return false;
    return r.invalidations.every((x,i,a)=>shape(x,['effectDigest','selectionDigest','measurementDigest','witnessDigest'])&&Object.values(x).every(digest)&&(!i||a[i-1].effectDigest<x.effectDigest));
  }catch{return false;}
}
