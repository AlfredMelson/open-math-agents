// Synthetic, nonposting first ownership correction. No operator can choose
// an amount. The pinned opening head must come from a separately reconciled
// complete journal export; signatures alone are not proof of actual ownership.
import { canonical, digest, factDigest, github, hash, independent, positive, sha256, shape, sortedUnique, trusted } from './wire.mjs';
export const PURPOSES = ['expanded-recognition-shadow','mathematical:verified-impact','e02:checking-efficiency','e01:marginal-shortening-shadow'];
const HEAD_FIELDS = ['schema','mode','workId','purposeId','effectDigest','policyDigest','sourceDigest','sourceCutDigest','originalMovementDigest','previousMovementDigest','originalValuationDigest','previousValuationDigest','units','complete','earned'];
const modern=p=>p===PURPOSES[0]||p===PURPOSES[3];
const compact=(v,p)=>modern(p)?canonical(v):JSON.stringify(v);
const entitlement=(w,p,a)=>modern(p)?hash(['lts.expansion.entitlement.v1',w,a]):sha256(JSON.stringify([w,p,a]));
function need(test,reason){if(!test)throw new Error(reason);}
function amounts(v,p,owners){
  need(sortedUnique(owners,github,50)&&owners.length>0&&positive(v.amountMinor)&&v.amountMinor>=owners.length,'invalid beneficiary census or allocation granularity');
  const q=Number(BigInt(v.amountMinor)/BigInt(owners.length)),r=Number(BigInt(v.amountMinor)%BigInt(owners.length));
  return owners.map((beneficiaryId,i)=>({beneficiaryId,entitlementId:entitlement(v.workId,p,beneficiaryId),minor:q+Number(i<r)}));
}
const equal=(a,b)=>canonical(a)===canonical(b);
export function prepareOwnershipCorrection(input,config){
  try{
    const {head,originalWire,custody,review}=input??{}, {trust,asOf,expectedHeadDigest,expectedCustodyDigest,expectedReviewDigest}=config??{};
    need(shape(head,HEAD_FIELDS)&&head.schema==='lts.recognition.ownership-opening.v1'&&head.mode==='synthetic-shadow-only'&&head.complete===true&&head.earned===false&&PURPOSES.includes(head.purposeId),'invalid opening scope');
    const p=head.purposeId;
    need(['effectDigest','policyDigest','sourceDigest','sourceCutDigest','originalMovementDigest','originalValuationDigest','previousMovementDigest','previousValuationDigest'].every(k=>digest(head[k]))&&head.previousMovementDigest===head.originalMovementDigest&&head.previousValuationDigest===head.originalValuationDigest&&sortedUnique(head.units,digest,64)&&head.units.length>0,'first correction requires exact original reservation and head');
    need(digest(expectedHeadDigest)&&hash(head)===expectedHeadDigest,'opening head differs from independently pinned census');
    need(trust instanceof Map&&trusted(custody,'all-family-ownership-head',trust,asOf)&&trusted(review,'all-family-ownership-review',trust,asOf)&&independent([custody,review],trust),'unresolved custody or ownership review');
    need(factDigest(custody)===expectedCustodyDigest&&factDigest(review)===expectedReviewDigest&&equal(custody.body,head),'unbound signed custody or review');
    const d=review.body;
    need(shape(d,['mode','headDigest','disposition','beneficiaries','witnessDigest','complete','earned'])&&d.mode==='synthetic-shadow-only'&&d.headDigest===factDigest(custody)&&d.disposition==='correct-ownership-only'&&digest(d.witnessDigest)&&d.complete===true&&d.earned===false,'ownership decision changed or economics unsupported');
    need(typeof originalWire==='string'&&Buffer.byteLength(originalWire)<=65536&&sha256(originalWire)===head.originalValuationDigest,'original valuation bytes changed');
    const v=JSON.parse(originalWire);
    need(compact(v,p)===originalWire&&v.workId===head.workId&&v.purposeId===p&&v.policyDigest===head.policyDigest&&digest(v.evidenceDigest)&&positive(v.amountMinor)&&Array.isArray(v.allocations),'original valuation scope changed');
    need(!modern(p)||(v.achievementDigest===head.effectDigest&&equal(v.newUnits,head.units)),'original effect or reserved units changed');
    const old=v.allocations.map(a=>a.beneficiaryId);
    need(equal(v.allocations,amounts(v,p,old)),'original allocations not deterministic');
    const allocations=amounts(v,p,d.beneficiaries);
    need(!equal(allocations,v.allocations),'no ownership change');
    const evidenceDigest=hash(['lts.recognition.ownership-revision-evidence.v1',expectedHeadDigest,factDigest(custody),factDigest(review)]);
    const after={...v,evidenceDigest,allocations};
    const wire=compact(after,p),valuationDigest=sha256(wire);
    const a=new Map(v.allocations.map(s=>[s.beneficiaryId,s.minor])),b=new Map(allocations.map(s=>[s.beneficiaryId,s.minor]));
    const deltas=[...new Set([...a.keys(),...b.keys()])].sort().map(beneficiaryId=>({beneficiaryId,entitlementId:entitlement(v.workId,p,beneficiaryId),minorDelta:(b.get(beneficiaryId)??0)-(a.get(beneficiaryId)??0)})).filter(s=>s.minorDelta!==0);
    need(deltas.length>0&&deltas.reduce((n,s)=>n+BigInt(s.minorDelta),0n)===0n,'nonconserving ownership correction');
    const plan={schema:'lts.recognition.ownership-correction-preflight.v1',mode:'synthetic-shadow-only',workId:v.workId,purposeId:p,effectDigest:head.effectDigest,policyDigest:head.policyDigest,sourceCutDigest:head.sourceCutDigest,headDigest:expectedHeadDigest,custodyDigest:factDigest(custody),reviewDigest:factDigest(review),originalMovementDigest:head.originalMovementDigest,previousMovementDigest:head.previousMovementDigest,originalValuationDigest:head.originalValuationDigest,reservedUnits:head.units,amountMinor:v.amountMinor,candidateWire:wire,candidateDigest:valuationDigest,deltas,earned:false,postingAuthorized:false};
    return {status:'prepared-nonposting-ownership-correction',plan,planDigest:hash(plan,262144),earned:false,postingAuthorized:false};
  }catch(e){return {status:'held',reason:e instanceof Error?e.message:'malformed',earned:false,postingAuthorized:false};}
}
