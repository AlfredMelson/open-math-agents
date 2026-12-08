// Candidate: one immutable, complete, prospective mixed-family cut in a fresh
// disposable shadow journal. No signature from a contributor grants custody.
import { canonical, digest, factDigest, github, hash, identifier, independent, positive,
  shape, sortedUnique, trusted } from './wire.mjs';
import { resolveSubmissionPriority } from './submission-priority.mjs';
import { prepareMarginalJournal,MARGINAL_PURPOSE } from './marginal-shortening-journal.mjs';
export const MIXED_KIND = 'unified-shadow-census';
export const MIXED_SCHEMA = 'lts.recognition.unified-cut.v1';
const BOUND = 128;
const PURPOSES = ['e02:checking-efficiency','mathematical:verified-impact','expanded-recognition-shadow','e01:marginal-shortening-shadow'];
const hold = reason => ({status:'held',reason,earned:false,issuanceEnabled:false,postingAuthorized:false});
const keys = ['workId','purposeId','valuationDigest','accountingDigest','policyDigest','effectDigest','units','sourceDigest','priorityCutDigest','selection'];
const selectionKeys = ['actorId','artifactDigest','claimDigest','targetId','admittedFrom','admittedThrough','policyDigest','admissionDigests','verificationDigests','verificationTimes'];
const key = r => r.valuationDigest;
const order = (a,b) => a<b?-1:a>b?1:0;
export function validMixedRow(r){
  const s=r?.selection;
  return shape(r,keys)&&identifier(r.workId)&&PURPOSES.includes(r.purposeId)&&
    ['valuationDigest','accountingDigest','policyDigest','effectDigest','sourceDigest','priorityCutDigest'].every(k=>digest(r[k]))&&
    sortedUnique(r.units,digest,64)&&r.units.length>0&&shape(s,selectionKeys)&&github(s.actorId)&&
    [s.artifactDigest,s.claimDigest,s.policyDigest].every(digest)&&s.policyDigest===r.policyDigest&&
    typeof s.targetId==='string'&&/^[A-Za-z0-9_][A-Za-z0-9_.:'-]{0,159}$/.test(s.targetId)&&
    positive(s.admittedFrom)&&s.admittedFrom===s.admittedThrough&&
    sortedUnique(s.admissionDigests,digest,256)&&s.admissionDigests.length>0&&
    sortedUnique(s.verificationDigests,digest,256)&&s.verificationDigests.length>0&&
    Array.isArray(s.verificationTimes)&&s.verificationTimes.length>0&&s.verificationTimes.length<=256&&
    s.verificationTimes.every((n,i)=>positive(n)&&n>=s.admittedThrough&&(!i||s.verificationTimes[i-1]<=n));
}
// All candidate source/custody bindings are provided by the independent
// normalized evidence adapter. This verifies chronology and exact bindings,
// not the truth of arbitrary mathematical or cross-family equivalence claims.
// A missing/ambiguous effect is held, never assigned to the first writer.
export function prepareUnifiedCut({expansionCutDigest,bindings,priorities,census,marginal=null}={},config={}){
  try{
    const {trust,asOf,expectedCensusDigest}=config;
    if(!(trust instanceof Map)||!positive(asOf)||!digest(expansionCutDigest)||!Array.isArray(bindings)||!bindings.length||bindings.length>BOUND||
       !Array.isArray(priorities)||!priorities.length||priorities.length>BOUND||!digest(expectedCensusDigest)||
       !trusted(census,MIXED_KIND,trust,asOf)||factDigest(census)!==expectedCensusDigest) return hold('unified_custody_unresolved');
    let marginalCutDigest=null;const marginalPositive=new Map(),marginalZero=new Set(),marginalEffects=new Set();
    if(marginal!==null){
      if(marginal.config?.trust!==trust||marginal.config?.asOf!==asOf||!independent([census,marginal.input?.policy,marginal.input?.frontier],trust)||
         !Array.isArray(marginal.input?.measurements)||!Array.isArray(marginal.input?.ownership)||
         [...marginal.input.measurements,...marginal.input.ownership].some(r=>!independent([census,r],trust)))return hold('unified_marginal_authority_unresolved');
      const p=prepareMarginalJournal(marginal.input,marginal.config);
      if(p.status!=='prepared-marginal-shadow-cut')return hold('unified_marginal_plan_unresolved');
      marginalCutDigest=p.digest;const doc=JSON.parse(p.wire);
      for(const row of doc.rows){const k=`${doc.priorityCutDigest}:${row.effectDigest}`;
        marginalEffects.add(row.effectDigest);if(row.valuation)marginalPositive.set(k,row);else marginalZero.add(k);}
    }
    const b=census.body;
    if(!shape(b,['mode','expansionCutDigest','marginalCutDigest','members','complete'])||b.mode!=='synthetic-shadow-only'||b.expansionCutDigest!==expansionCutDigest||b.marginalCutDigest!==marginalCutDigest||b.complete!==true||
       !sortedUnique(b.members,digest,BOUND)||b.members.length!==bindings.length) return hold('unified_census_incomplete');
    const byPriority=new Map();
    for(const p of priorities){
      if(p.config?.trust!==trust||p.config?.asOf!==asOf||!independent([census,p.input?.schedule,p.input?.cut],trust)||
         !Array.isArray(p.input?.entries)||p.input.entries.some(e=>[e.admission,e.verdict,e.effect].some(x=>!independent([census,x],trust))))return hold('unified_priority_authority_unresolved');
      const reviewed=resolveSubmissionPriority(p.input,p.config);
      if(reviewed.status!=='complete-priority-review'||reviewed.decisions.some(d=>d.status==='held'||d.status==='pending')||byPriority.has(reviewed.cutDigest))return hold('unified_priority_incomplete');
      byPriority.set(reviewed.cutDigest,reviewed);
    }
    const rows=[],work=new Set(),values=new Set(),effects=new Set(),units=new Set(),priorityMembers=new Set();
    for(const r of bindings){
      if(!validMixedRow(r)||work.has(r.workId)||values.has(r.valuationDigest)||effects.has(r.effectDigest)||r.units.some(u=>units.has(u))) return hold('unified_semantic_overlap_or_invalid_binding');
      const p=byPriority.get(r.priorityCutDigest);
      const decision=p?.decisions.find(d=>d.effectDigest===r.effectDigest);
      if(!decision||decision.status!=='priority-selected'||canonical(decision.selection)!==canonical(r.selection))return hold('unified_selected_submission_changed');
      const k=`${r.priorityCutDigest}:${r.effectDigest}`;
      if(r.purposeId===MARGINAL_PURPOSE){const m=marginalPositive.get(k);if(!m||m.valuationDigest!==r.valuationDigest||m.accountingDigest!==r.accountingDigest||m.sourceDigest!==r.sourceDigest||m.valuation.workId!==r.workId||m.valuation.policyDigest!==r.policyDigest||canonical(m.valuation.newUnits)!==canonical(r.units))return hold('unified_marginal_valuation_changed');}
      else if(marginalEffects.has(r.effectDigest))return hold('unified_marginal_effect_misclassified');
      priorityMembers.add(k);
      work.add(r.workId);values.add(r.valuationDigest);effects.add(r.effectDigest);for(const u of r.units)units.add(u);
      rows.push(r);
    }
    // Do not silently drop a verified selected competitor from the supplied
    // admission census. Independent custody must include every selected effect.
    for(const p of byPriority.values()) for(const d of p.decisions) if(d.status==='priority-selected'&&!priorityMembers.has(`${p.cutDigest}:${d.effectDigest}`)&&!marginalZero.has(`${p.cutDigest}:${d.effectDigest}`))return hold('unified_omitted_selected_effect');
    if([...marginalPositive.keys()].some(k=>!priorityMembers.has(k)))return hold('unified_marginal_candidate_omitted');
    if([...marginalZero].some(k=>!byPriority.has(k.split(':')[0])))return hold('unified_marginal_priority_census_omitted');
    const members=rows.map(r=>hash(['lts.unified.member.v1',r])).sort();
    if(canonical(members)!==canonical(b.members))return hold('unified_census_membership_changed');
    rows.sort((a,b)=>order(key(a),key(b)));
    const cut={schema:MIXED_SCHEMA,mode:'synthetic-shadow-only',expansionCutDigest,marginalCutDigest,censusDigest:expectedCensusDigest,entries:rows,earned:false};
    const wire=canonical(cut,2*1024*1024);
    return {status:'prepared-unified-shadow-cut',wire,digest:hash(cut,2*1024*1024),entryCount:rows.length,earned:false,issuanceEnabled:false,postingAuthorized:false};
  }catch{return hold('unified_malformed_or_over_budget');}
}
