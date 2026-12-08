// Candidate continuity verifier. A complete authenticated admission census is
// retained across cuts, including claims which are still awaiting a verdict.
// This is an offline reference, not a production ingress adapter or issuer.
import { canonical, factDigest, hash, digest } from './wire.mjs';
import { resolveSubmissionPriority } from './submission-priority.mjs';
const held = reason => ({status:'held', reason, earned:false, issuanceEnabled:false, postingAuthorized:false});
const selectedIdentity = s => s && [s.actorId,s.artifactDigest,s.claimDigest,s.targetId,s.admittedFrom,s.admittedThrough,s.policyDigest];
const same = (a,b) => canonical(a) === canonical(b);

export function verifyPriorityContinuation(previous, next, { expectedPreviousCutDigest, booked=[] }={}) {
  try {
    if (!digest(expectedPreviousCutDigest) || !Array.isArray(booked) || booked.length>256) return held('continuity_authority_unresolved');
    const p=resolveSubmissionPriority(previous.input,previous.config), n=resolveSubmissionPriority(next.input,next.config);
    if (p.status!=='complete-priority-review'||n.status!=='complete-priority-review'||p.cutDigest!==expectedPreviousCutDigest) return held('continuity_cut_unverified');
    const pb=previous.input.cut.body, nb=next.input.cut.body;
    if (!['repositoryId','scopeDigest','clockDomainDigest','scheduleDigest'].every(k=>same(pb[k],nb[k])) ||
        !same(pb.channels.map(x=>x.channel),nb.channels.map(x=>x.channel)) || nb.through<=pb.through || next.config.asOf<previous.config.asOf ||
        pb.channels.some((x,i)=>nb.channels[i].through<x.through)) return held('continuity_frontier_regressed_or_changed');
    const old=new Map(previous.input.entries.map(e=>[factDigest(e.admission),e]));
    const current=new Map(next.input.entries.map(e=>[factDigest(e.admission),e]));
    for (const [k,e] of old) {
      const f=current.get(k);
      if (!f) return held('continuity_prior_admission_omitted');
      if (e.verdict.body.status!=='unresolved' && factDigest(e.verdict)!==factDigest(f.verdict)) return held('continuity_final_verdict_changed');
      const a=e.effect.body,b=f.effect.body;
      if ((a.effectDigest!==null && a.effectDigest!==b.effectDigest) ||
          (a.relationship==='established' && b.relationship!=='established') ||
          (a.claimant!=='unresolved' && a.claimant!==b.claimant)) return held('continuity_established_effect_changed');
    }
    for (const [k,e] of current) if (!old.has(k) && e.admission.body.admittedFrom<=pb.through) return held('continuity_backdated_or_omitted_admission');
    const oldDecisions=new Map(p.decisions.map(d=>[d.effectDigest,d]));
    const newDecisions=new Map(n.decisions.map(d=>[d.effectDigest,d]));
    const seen=new Set();
    for (const row of booked) {
      if (!digest(row?.effectDigest)||seen.has(row.effectDigest)) return held('continuity_booked_census_invalid');
      seen.add(row.effectDigest);
      const a=oldDecisions.get(row.effectDigest),b=newDecisions.get(row.effectDigest);
      if (a?.status!=='priority-selected'||b?.status!=='priority-selected'||!same(selectedIdentity(a.selection),selectedIdentity(row.selection))||!same(selectedIdentity(a.selection),selectedIdentity(b.selection))) return held('continuity_booked_priority_conflict');
    }
    // All earlier unresolved observations remain in the next verified cut.
    // Unresolved or tied decisions remain held by the original resolver.
    const body={schema:'lts.priority.continuation.v1', previousCutDigest:p.cutDigest, nextCutDigest:n.cutDigest,
      previousThrough:pb.through, through:nb.through, admissions:[...current.keys()].sort(), booked:[...seen].sort(), decisions:n.decisions};
    return {status:'verified-priority-continuation', body, digest:hash(body,2*1024*1024), earned:false, issuanceEnabled:false, postingAuthorized:false};
  } catch {return held('continuity_invalid_or_over_budget');}
}
