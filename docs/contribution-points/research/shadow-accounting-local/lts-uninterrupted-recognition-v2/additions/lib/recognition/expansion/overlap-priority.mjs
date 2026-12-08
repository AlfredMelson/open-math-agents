// Bounded prospective expansion admission chain. All signatures are verified by
// the existing resolver; SQL pins this exact externally verified snapshot and
// checks its continuity, selected receipts and durable reservations.
import { canonical, digest, factDigest, hash, sorted } from './wire.mjs';
import { resolveSubmissionPriority } from './submission-priority.mjs';
import { verifyPriorityContinuation } from './priority-continuity.mjs';
import { validMixedRow } from './unified-cut.mjs';
const held = reason => ({ status:'held', reason, earned:false, postingAuthorized:false });
const same = (a,b) => canonical(a, 2097152) === canonical(b, 2097152);
const identity = s => s && [s.actorId,s.artifactDigest,s.claimDigest,s.targetId,s.admittedFrom,s.admittedThrough,s.policyDigest];
export function pinPriority(input, config, previous=null, reserved=[]) {
  try {
    const reviewed=resolveSubmissionPriority(input,config);
    if(reviewed.status!=='complete-priority-review')return held(reviewed.reason);
    if(previous) {
      const p=pinPriority(previous.input,previous.config);
      if(p.status!=='verified-priority-pin')return held('previous_priority_pin_changed');
      const priorBody={...p.body,parentPriorityDigest:previous.parentPriorityDigest??null};
      if(hash(priorBody,2097152)!==previous.pinDigest)return held('previous_priority_pin_changed');
      const next=verifyPriorityContinuation({input:previous.input,config:previous.config},{input,config},
        {expectedPreviousCutDigest:p.body.priorityCutDigest,booked:reserved});
      if(next.status!=='verified-priority-continuation')return held(next.reason);
    } else if(reserved.length)return held('reserved_without_previous_pin');
    const b=input.cut.body;
    const body={schema:'lts.recognition.overlap-priority.v1',mode:'synthetic-shadow-only',priorityCutDigest:reviewed.cutDigest,
      parentPriorityDigest:previous?.pinDigest??null,repositoryId:b.repositoryId,scopeDigest:b.scopeDigest,clockDomainDigest:b.clockDomainDigest,
      scheduleDigest:b.scheduleDigest,through:b.through,asOf:config.asOf,channels:b.channels,cut:input.cut,schedule:input.schedule,
      admissions:input.entries.map(e=>({id:factDigest(e.admission),admission:e.admission,verdict:e.verdict,effect:e.effect})).sort((a,b)=>a.id<b.id?-1:a.id>b.id?1:0),
      decisions:reviewed.decisions,earned:false};
    // Duplicate exact admissions are rejected for a one-row-per-admission durable snapshot.
    if(body.admissions.length!==new Set(body.admissions.map(a=>a.id)).size)return held('duplicate_admission_in_pin');
    const wire=canonical(body,2097152);return {status:'verified-priority-pin',body,wire,digest:hash(body,2097152),earned:false,postingAuthorized:false};
  }catch{return held('priority_pin_invalid_or_over_budget');}
}
export function prepareOverlapCut({expansionCutDigest, pin, descriptors, reserved=[], openingOtherEntries=[], marginalCutDigest=null}={}) {
  try {
    if(pin?.status!=='verified-priority-pin'||hash(pin.body,2097152)!==pin.digest||canonical(pin.body,2097152)!==pin.wire||
       !digest(expansionCutDigest)||!Array.isArray(descriptors)||!Array.isArray(reserved)||!Array.isArray(openingOtherEntries)||
       descriptors.length+openingOtherEntries.length>128||reserved.length>256||
       (marginalCutDigest!==null&&!digest(marginalCutDigest))||
       (pin.body.parentPriorityDigest!==null&&(openingOtherEntries.length||marginalCutDigest!==null)))return held('overlap_cut_input_invalid');
    const selected=new Map(pin.body.decisions.filter(d=>d.status==='priority-selected').map(d=>[d.effectDigest,d.selection]));
    const all=[...reserved,...openingOtherEntries],entries=[...openingOtherEntries];
    const works=new Set(),effects=new Set(),units=new Set(),valuations=new Set();
    const reserve=r=>{if(!validMixedRow(r)||works.has(r.workId)||effects.has(r.effectDigest)||valuations.has(r.valuationDigest)||r.units.some(u=>units.has(u)))return false;
      works.add(r.workId);effects.add(r.effectDigest);valuations.add(r.valuationDigest);for(const u of r.units)units.add(u);return true;};
    for(const r of all){if(!reserve(r))return held('previous_reservation_conflict');if(r.purposeId==='expanded-recognition-shadow'){
      if(!same(identity(selected.get(r.effectDigest)),identity(r.selection)))return held('reserved_priority_changed');selected.delete(r.effectDigest);}}
    for(const d of descriptors){const s=selected.get(d.effectDigest);if(!s)return held('candidate_not_selected_by_complete_priority_cut');
      if(d.purposeId!=='expanded-recognition-shadow'||s.actorId!==d.actorId||s.artifactDigest!==d.artifactDigest||s.claimDigest!==d.claimDigest||
        s.targetId!==d.targetId||s.policyDigest!==d.policyDigest||s.admittedFrom!==d.ordinal||!s.verificationDigests.includes(d.verificationDigest))return held('candidate_source_priority_changed');
      const r=Object.fromEntries(['workId','purposeId','valuationDigest','accountingDigest','policyDigest','effectDigest','units','sourceDigest'].map(k=>[k,d[k]]));
      Object.assign(r,{priorityCutDigest:pin.body.priorityCutDigest,selection:s});if(!reserve(r))return held('global_reserved_effect_overlap');entries.push(r);selected.delete(d.effectDigest);
    }
    if(selected.size)return held('selected_effect_omitted');
    entries.sort((a,b)=>a.valuationDigest<b.valuationDigest?-1:a.valuationDigest>b.valuationDigest?1:0);
    const doc={schema:'lts.recognition.unified-cut.v1',mode:'synthetic-shadow-only',expansionCutDigest,marginalCutDigest,
      // This commits the whole bounded cut, not a single 64 KiB receipt.
      censusDigest:hash(['lts.overlap.census.v1',pin.digest,entries],2097152),entries,earned:false};
    return {status:'prepared-overlap-cut',wire:canonical(doc,2097152),digest:hash(doc,2097152),entryCount:entries.length,earned:false,postingAuthorized:false};
  }catch{return held('overlap_cut_invalid_or_over_budget');}
}
