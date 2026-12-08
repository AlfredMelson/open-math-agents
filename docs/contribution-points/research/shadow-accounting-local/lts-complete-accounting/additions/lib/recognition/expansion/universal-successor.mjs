// Nonposting all-family successor compiler. A complete independently signed
// parent reservation census is mandatory; caller cannot drop unresolved work.
// This is an evidence/identity preflight, not a SQL rotation or award command.
import { canonical,digest,factDigest,hash,identifier,independent,positive,shape,sortedUnique,trusted } from './wire.mjs';
import { resolveSubmissionPriority } from './submission-priority.mjs';
import { verifyPriorityContinuation } from './priority-continuity.mjs';
import { validMixedRow } from './unified-cut.mjs';
import { prepareMarginalJournal,MARGINAL_PURPOSE } from './marginal-shortening-journal.mjs';
const PURPOSES=['e02:checking-efficiency','mathematical:verified-impact','expanded-recognition-shadow',MARGINAL_PURPOSE];
const MAX=2097152, sortRows=a=>[...a].sort((a,b)=>a.groupId<b.groupId?-1:a.groupId>b.groupId?1:0);
const same=(a,b)=>canonical(a,MAX)===canonical(b,MAX), need=(v,r)=>{if(!v)throw new Error(r);};
const held=reason=>({status:'held',reason,earned:false,postingAuthorized:false});
const identity=s=>s&&[s.actorId,s.artifactDigest,s.claimDigest,s.targetId,s.admittedFrom,s.admittedThrough,s.policyDigest];
const member=r=>hash(['lts.universal.reservation.v1',r]);
const economics=r=>[r.effectDigest,identity(r.selection),r.previousBestChars,r.bestChars,r.cumulativeMinor,r.marginalMinor,r.measurement.body.normalizedChars,r.ownership.body.beneficiaries,r.valuation?.newUnits??[]];
export const UNIVERSAL_PARENT='universal-rotation-parent';
export const UNIVERSAL_SUCCESSOR='universal-rotation-successor';
export function prepareUniversalSuccessor({parent,approval,groups,previousReservations,newBindings,legacyReservations=[]}={},config={}){
 try{
  const {trust,asOf,expectedParentDigest,expectedApprovalDigest,activeCutDigest}=config;
  need(trust instanceof Map&&positive(asOf)&&digest(activeCutDigest)&&digest(expectedParentDigest)&&digest(expectedApprovalDigest)&&trusted(parent,UNIVERSAL_PARENT,trust,asOf)&&trusted(approval,UNIVERSAL_SUCCESSOR,trust,asOf)&&independent([parent,approval],trust)&&factDigest(parent)===expectedParentDigest&&factDigest(approval)===expectedApprovalDigest,'universal_custody_unresolved');
  need(Array.isArray(groups)&&groups.length>=4&&groups.length<=128&&Array.isArray(previousReservations)&&previousReservations.length<=256&&Array.isArray(newBindings)&&newBindings.length<=128&&Array.isArray(legacyReservations)&&legacyReservations.length<=256,'universal_census_bound');
  const ids=new Set(),families=new Set(),groupRows=[],successors=[],allWorks=new Set(),allEffects=new Set(),allUnits=new Set(),allValues=new Set(),oldByEffect=new Map(),newByEffect=new Map(),zeroEffects=new Set();
  const reserve=(r,legacy=false)=>{need((legacy?shape(r,['workId','effectDigest','units'])&&identifier(r.workId)&&digest(r.effectDigest)&&sortedUnique(r.units,digest,64)&&r.units.length>0:validMixedRow(r))&&!allWorks.has(r.workId)&&!allEffects.has(r.effectDigest)&&!r.units.some(u=>allUnits.has(u))&&(legacy||!allValues.has(r.valuationDigest)),'universal_global_reservation_overlap');allWorks.add(r.workId);allEffects.add(r.effectDigest);for(const u of r.units)allUnits.add(u);if(!legacy)allValues.add(r.valuationDigest);};
  for(const r of legacyReservations)reserve(r,true);
  for(const r of previousReservations){need(shape(r,['groupId','binding'])&&identifier(r.groupId),'universal_previous_reservation_invalid');reserve(r.binding);oldByEffect.set(r.binding.effectDigest,r);}
  for(const r of newBindings){need(shape(r,['groupId','binding'])&&identifier(r.groupId),'universal_new_binding_invalid');reserve(r.binding);newByEffect.set(r.binding.effectDigest,r);}
  for(const g of sortRows(groups)){
   need(shape(g,['groupId','purpose','previous','next','previousMarginal','nextMarginal'])&&identifier(g.groupId)&&!ids.has(g.groupId)&&PURPOSES.includes(g.purpose),'universal_family_group_invalid');ids.add(g.groupId);families.add(g.purpose);
   for(const p of [g.previous,g.next]){
    need(p?.config?.trust instanceof Map&&p.config.asOf<=asOf,'universal_group_authority_unresolved');
    const custody=[trust.get(parent.issuer).publicKey,trust.get(approval.issuer).publicKey];
    need([...p.config.trust.values()].every(k=>custody.every(c=>!c.equals(k.publicKey))),'universal_group_custody_alias');
   }
   const before=resolveSubmissionPriority(g.previous.input,g.previous.config),after=resolveSubmissionPriority(g.next.input,g.next.config);
   need(before.status==='complete-priority-review'&&after.status==='complete-priority-review','universal_priority_unverified');
   const old=previousReservations.filter(r=>r.groupId===g.groupId),fresh=newBindings.filter(r=>r.groupId===g.groupId);
   need([...old,...fresh].every(r=>r.binding.purposeId===g.purpose),'universal_family_mismatch');
   const continuation=verifyPriorityContinuation(g.previous,g.next,{expectedPreviousCutDigest:before.cutDigest,booked:old.map(r=>({effectDigest:r.binding.effectDigest,selection:r.binding.selection}))});
   need(continuation.status==='verified-priority-continuation','universal_priority_continuity:'+continuation.reason);
   let oldMarginalDigest=null,nextMarginalDigest=null,oldMarginal=new Map(),nextMarginal=new Map();
   if(g.purpose===MARGINAL_PURPOSE){
    const evaluate=(m,p)=>{need(m&&m.input.priorityInput===p.input&&m.input.priorityConfig===p.config&&m.config.trust===p.config.trust,'universal_marginal_priority_unbound');const r=prepareMarginalJournal(m.input,m.config);need(r.status==='prepared-marginal-shadow-cut','universal_marginal_unverified');return r;};
    const a=evaluate(g.previousMarginal,g.previous),b=evaluate(g.nextMarginal,g.next);oldMarginalDigest=a.digest;nextMarginalDigest=b.digest;
    const aw=JSON.parse(a.wire),bw=JSON.parse(b.wire);
    need(same(aw.policy,bw.policy)&&same(aw.frontier,bw.frontier),'universal_marginal_original_frontier_changed');
    oldMarginal=new Map(aw.rows.map(r=>[r.effectDigest,r]));nextMarginal=new Map(bw.rows.map(r=>[r.effectDigest,r]));
    for(const [effect,r] of oldMarginal){const n=nextMarginal.get(effect);need(n&&same(economics(r),economics(n)),'universal_marginal_low_water_or_prior_share_changed');}
    for(const r of bw.rows)if(!r.valuation){need(!allEffects.has(r.effectDigest)&&!zeroEffects.has(r.effectDigest),'universal_zero_increment_overlap');zeroEffects.add(r.effectDigest);}
   }else need(g.previousMarginal===null&&g.nextMarginal===null,'universal_marginal_misclassified');
   const check=(decisions,rows,marginal,previous)=>{
    const byEffect=new Map(rows.map(r=>[r.binding.effectDigest,r.binding]));
    for(const d of decisions.filter(d=>d.status==='priority-selected')){
     const m=marginal.get(d.effectDigest);if(m&&!m.valuation){need(!byEffect.has(d.effectDigest),'universal_zero_increment_awarded');continue;}
     const b=byEffect.get(d.effectDigest);need(b&&same(identity(b.selection),identity(d.selection)),'universal_selected_effect_omitted_or_changed');
     if(!previous&&!oldByEffect.has(d.effectDigest))need(same(b.selection,d.selection)&&b.priorityCutDigest===after.cutDigest,'universal_new_exact_priority_changed');
     if(m){need(m.valuation&&same(b.units,m.valuation.newUnits)&&b.workId===m.valuation.workId&&b.policyDigest===m.valuation.policyDigest,'universal_marginal_binding_changed');if(previous||!oldByEffect.has(d.effectDigest))need(b.valuationDigest===m.valuationDigest&&b.accountingDigest===m.accountingDigest&&b.sourceDigest===m.sourceDigest,'universal_marginal_valuation_changed');}
     byEffect.delete(d.effectDigest);
    }
    need(byEffect.size===0,'universal_unselected_award');
   };
   check(before.decisions,old,oldMarginal,true);check(after.decisions,[...old,...fresh],nextMarginal,false);
   groupRows.push({groupId:g.groupId,purpose:g.purpose,priorityCutDigest:before.cutDigest,marginalCutDigest:oldMarginalDigest});
   successors.push({groupId:g.groupId,purpose:g.purpose,priorityCutDigest:after.cutDigest,continuationDigest:continuation.digest,marginalCutDigest:nextMarginalDigest});
  }
  need(PURPOSES.every(x=>families.has(x))&&[...previousReservations,...newBindings].every(r=>ids.has(r.groupId)),'universal_family_census_incomplete');
  const previousMembers=previousReservations.map(member).sort(),nextMembers=newBindings.map(member).sort(),legacyMembers=legacyReservations.map(r=>hash(['lts.universal.legacy-reservation.v1',r])).sort();
  const opening={mode:'synthetic-shadow-only',activeCutDigest,groups:groupRows,previousMembers,legacyMembers,complete:true};
  const next={mode:'synthetic-shadow-only',parentDigest:expectedParentDigest,groups:successors,nextMembers,complete:true};
  need(same(parent.body,opening)&&same(approval.body,next),'universal_signed_census_mismatch');
  const doc={schema:'lts.recognition.universal-successor.v1',mode:'synthetic-shadow-only',parentCutDigest:activeCutDigest,parentDigest:expectedParentDigest,approvalDigest:expectedApprovalDigest,groups:successors,previousReservations:previousMembers,legacyReservations:legacyMembers,newBindings:[...newBindings].sort((a,b)=>a.binding.valuationDigest<b.binding.valuationDigest?-1:1),earned:false};
  return {status:'prepared-nonposting-universal-successor',wire:canonical(doc,MAX),digest:hash(doc,MAX),entryCount:newBindings.length,familyCount:families.size,earned:false,postingAuthorized:false};
 }catch(e){return held(e instanceof Error?e.message:'universal_rotation_malformed');}
}
