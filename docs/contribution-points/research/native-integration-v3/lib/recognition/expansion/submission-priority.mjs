// Offline, non-issuing submission-priority candidate. No contributor-supplied clocks.
// A channel describes ingress, never the ordinary/batch checker that later handles it.
import { canonical, digest, factDigest, github, hash, independent, positive, shape,
  sortedUnique, trusted } from './wire.mjs';

export const SUBMISSION_CHANNELS = Object.freeze(['github-pr', 'registered-branch', 'site-receipt']);
export const PRIORITY_KINDS = Object.freeze({schedule:'priority-policy-schedule', cut:'priority-source-cut',
  verdict:'priority-verdict', effect:'priority-semantic-effect', withdrawal:'priority-withdrawal'});
const channelId=x=>typeof x==='string'&&/^[a-z][a-z0-9-]{0,39}$/.test(x);
const sourceId=x=>typeof x==='string'&&/^[A-Za-z0-9][A-Za-z0-9_.:/@-]{0,199}$/.test(x);
const countLimit=256;
const cmp=(a,b)=>a<b?-1:a>b?1:0;
const held=reason=>({status:'held',reason,decisions:[],earned:false,issuanceEnabled:false,postingAuthorized:false});
export const priorityEntryDigest=entry=>hash(['lts.priority.entry.v1',entry],128*1024);
const exactIdentity=a=>hash(['lts.priority.submitted-artifact.v1',a.actorId,a.artifactDigest,a.claimDigest,a.targetId]);
const exactClaimArtifact=a=>hash(['lts.priority.exact-claim-artifact.v1',a.artifactDigest,a.claimDigest,a.targetId]);
const validInterval=(a,b)=>positive(a)&&positive(b)&&a<=b;

function verifySchedule(schedule,config){
  const {trust,asOf,clockDomainDigest,expectedScheduleDigest}=config;
  if(!trusted(schedule,PRIORITY_KINDS.schedule,trust,asOf)||factDigest(schedule)!==expectedScheduleDigest) return false;
  const b=schedule.body;
  return shape(b,['clockDomainDigest','intervals'])&&b.clockDomainDigest===clockDomainDigest&&
    Array.isArray(b.intervals)&&b.intervals.length>0&&b.intervals.length<=64&&b.intervals.every((x,i)=>
      shape(x,['from','before','policyDigest'])&&positive(x.from)&&positive(x.before)&&x.from<x.before&&digest(x.policyDigest)&&
      (!i||b.intervals[i-1].before<=x.from));
}
function policyFor(schedule,from,through){
  return schedule.body.intervals.find(x=>x.from<=from&&through<x.before)?.policyDigest??null;
}
function checkEntry(entry,cut,schedule,config){
  const {trust,asOf,repositoryId,scopeDigest,clockDomainDigest,channels,verificationContexts}=config;
  const withdrawn=Object.hasOwn(entry??{},'withdrawal');
  if(!shape(entry,withdrawn?['admission','verdict','effect','withdrawal']:['admission','verdict','effect'])) return null;
  const {admission,verdict,effect,withdrawal}=entry;
  const a=admission?.body,v=verdict?.body,e=effect?.body;
  if(!shape(a,['repositoryId','scopeDigest','channel','sourceId','revisionDigest','artifactDigest','claimDigest','targetId',
    'actorId','clockDomainDigest','admittedFrom','admittedThrough','witnessDigest','live'])||
    a.repositoryId!==repositoryId||a.scopeDigest!==scopeDigest||!channels.includes(a.channel)||!sourceId(a.sourceId)||
    ![a.revisionDigest,a.artifactDigest,a.claimDigest,a.witnessDigest].every(digest)||!sourceId(a.targetId)||!github(a.actorId)||
    a.clockDomainDigest!==clockDomainDigest||!validInterval(a.admittedFrom,a.admittedThrough)||a.admittedThrough>cut.body.through||
    a.live!==true||!trusted(admission,'priority-admission:'+a.channel,trust,asOf))return null;
  const admissionDigest=factDigest(admission);
  if(!shape(v,['admissionDigest','artifactDigest','claimDigest','status','checkedAt','verificationDigest','contextDigest'])||
    v.admissionDigest!==admissionDigest||v.artifactDigest!==a.artifactDigest||v.claimDigest!==a.claimDigest||
    !['verified','invalid','unresolved'].includes(v.status)||
    (v.status==='unresolved'?(v.checkedAt!==null||v.verificationDigest!==null||v.contextDigest!==null):
      (!positive(v.checkedAt)||v.checkedAt<a.admittedFrom||v.checkedAt>asOf||!digest(v.verificationDigest)||!digest(v.contextDigest)))||
    !trusted(verdict,PRIORITY_KINDS.verdict,trust,asOf))return null;
  if(!shape(e,['admissionDigest','verdictDigest','effectDigest','relationship','claimant','witnessDigest'])||
    e.admissionDigest!==admissionDigest||e.verdictDigest!==factDigest(verdict)||
    (e.effectDigest!==null&&!digest(e.effectDigest))||!['established','possible','unknown'].includes(e.relationship)||
    (e.relationship==='unknown')!==(e.effectDigest===null)||!['eligible','ineligible','unresolved'].includes(e.claimant)||
    !digest(e.witnessDigest)||!trusted(effect,PRIORITY_KINDS.effect,trust,asOf)||
    !independent([schedule,cut,admission,verdict,effect],trust))return null;
  // A withdrawal is a signed fact by its own authority, for the submitting actor only. It keeps the admission in the
  // cut (nothing is deleted) and excludes it from selection; a retry needs its own admission.
  if(withdrawn){
    const w=withdrawal?.body;
    if(!shape(w,['admissionDigest','actorId','withdrawnAt','witnessDigest'])||w.admissionDigest!==admissionDigest||
      w.actorId!==a.actorId||!positive(w.withdrawnAt)||w.withdrawnAt<a.admittedFrom||w.withdrawnAt>asOf||!digest(w.witnessDigest)||
      !trusted(withdrawal,PRIORITY_KINDS.withdrawal,trust,asOf)||!independent([schedule,cut,admission,verdict,effect,withdrawal],trust))return null;
  }
  // A verdict reached under a verifier context (toolchain, library, axiom rules) the policy does not accept is not a
  // check of this claim: the submission stays pending until re-checked, keeping its admission. It is never invalid.
  const checked=v.status!=='unresolved'&&verificationContexts.includes(v.contextDigest),verdictStatus=checked?v.status:'unresolved';
  const status=withdrawn||verdictStatus==='invalid'||e.claimant==='ineligible'?'excluded':
    verdictStatus==='verified'&&e.relationship==='established'&&e.claimant==='eligible'?'eligible':'unresolved';
  return {admissionDigest,entryDigest:priorityEntryDigest(entry),sourceId:a.sourceId,channel:a.channel,
    revisionDigest:a.revisionDigest,artifactDigest:a.artifactDigest,claimDigest:a.claimDigest,targetId:a.targetId,
    actorId:a.actorId,from:a.admittedFrom,through:a.admittedThrough,checkedAt:checked?v.checkedAt:null,
    verificationDigest:checked?v.verificationDigest:null,contextDigest:checked?v.contextDigest:null,effectDigest:e.effectDigest,identity:exactIdentity(a),claimArtifact:exactClaimArtifact(a),verdictStatus,status,withdrawn,
    retryAlias:!withdrawn&&verdictStatus==='unresolved'&&e.relationship==='established'&&e.claimant==='eligible'};
}

/** An authenticated complete cut, not file arrival, supplies priority. Returns no points or beneficiaries.
 * `through` is the covered admission frontier; verification may happen later, up to `asOf`.
 * A duplicate/obsolete/closed-without-check status MUST be normalized as unresolved, not invalid.
 * Channel evidence adapters must establish the exact version's admission interval separately.
 */
export function resolveSubmissionPriority({entries,cut,schedule}={},config={}){
  try{
    const {trust,asOf,repositoryId,scopeDigest,clockDomainDigest,channels,expectedCutDigest,verificationContexts}=config;
    if(!(trust instanceof Map)||!sortedUnique(verificationContexts,digest,16)||!verificationContexts.length||!positive(asOf)||!positive(repositoryId)||!digest(scopeDigest)||!digest(clockDomainDigest)||
      !sortedUnique(channels,channelId,16)||!channels.length||!Array.isArray(entries)||entries.length>countLimit||
      !digest(expectedCutDigest)||!verifySchedule(schedule,config)||!trusted(cut,PRIORITY_KINDS.cut,trust,asOf)||
      factDigest(cut)!==expectedCutDigest||!independent([schedule,cut],trust))return held('priority_authority_unresolved');
    const b=cut.body;
    if(!shape(b,['repositoryId','scopeDigest','clockDomainDigest','through','scheduleDigest','channels','members','complete'])||
      b.repositoryId!==repositoryId||b.scopeDigest!==scopeDigest||b.clockDomainDigest!==clockDomainDigest||
      b.scheduleDigest!==config.expectedScheduleDigest||!positive(b.through)||b.through>asOf||b.complete!==true||
      !sortedUnique(b.members,digest,countLimit)||!Array.isArray(b.channels)||b.channels.length!==channels.length||
      !b.channels.every((c,i)=>shape(c,['channel','through','witnessDigest','complete'])&&c.channel===channels[i]&&
        c.complete===true&&positive(c.through)&&c.through>=b.through&&c.through<=asOf&&digest(c.witnessDigest)))return held('incomplete_cross_channel_admission_cut');
    const members=[...new Set(entries.map(priorityEntryDigest))].sort();
    if(canonical(members)!==canonical(b.members))return held('priority_cut_membership_mismatch');
    const observations=[],byAdmission=new Map(),byCoordinate=new Map();
    for(const entry of entries){
      const row=checkEntry(entry,cut,schedule,config);
      if(!row)return held('unbound_admission_or_verdict');
      const prior=byAdmission.get(row.admissionDigest);
      if(prior&&prior.entryDigest!==row.entryDigest)return held('conflicting_exact_submission_assessments');
      if(prior)continue;
      const coordinate=canonical([row.channel,row.sourceId,row.revisionDigest,row.targetId,row.claimDigest]);
      if(byCoordinate.has(coordinate)&&byCoordinate.get(coordinate)!==row.admissionDigest)return held('conflicting_source_revision_receipts');
      byAdmission.set(row.admissionDigest,row);byCoordinate.set(coordinate,row.admissionDigest);observations.push(row);
    }
    if(observations.some(r=>r.effectDigest===null&&r.status!=='excluded'))return held('unknown_semantic_scope');
    // A definitive contradiction on the same bound claim and proof bytes is
    // not resolved by the faster result (or a different submitting account).
    const verdicts=new Map();
    for(const r of observations){
      if(r.verdictStatus==='unresolved')continue;
      if(verdicts.has(r.claimArtifact)&&verdicts.get(r.claimArtifact)!==r.verdictStatus)return held('contradictory_exact_artifact_verification');
      verdicts.set(r.claimArtifact,r.verdictStatus);
    }
    // In one priority scope, same exact artifact/claim cannot be asserted as
    // two different priority effects merely by changing submitting account.
    const effectOf=new Map();
    for(const r of observations.filter(r=>r.status!=='excluded')){
      if(effectOf.has(r.claimArtifact)&&effectOf.get(r.claimArtifact)!==r.effectDigest)return held('same_artifact_competing_effect_scopes');
      effectOf.set(r.claimArtifact,r.effectDigest);
    }
    const groups=new Map();
    for(const r of observations){if(!r.effectDigest)continue;const group=groups.get(r.effectDigest)??[];group.push(r);groups.set(r.effectDigest,group);}
    const decisions=[];
    for(const [effectDigest,rows] of [...groups].sort(([a],[b])=>cmp(a,b))){
      const valid=rows.filter(r=>r.status==='eligible'),proven=new Set(valid.map(r=>r.identity));
      // An unchecked admission of bytes this actor later proved is the same submission, not a rival:
      // identical retries keep original priority. Unsettled claimant or effect link still holds.
      const isAlias=r=>r.status==='unresolved'&&r.retryAlias&&proven.has(r.identity);
      const aliases=rows.filter(isAlias),pending=rows.filter(r=>r.status==='unresolved'&&!isAlias(r));
      const sortedRows=[...rows].sort((a,b)=>cmp(a.admissionDigest,b.admissionDigest));
      // Why each competitor won, lost or held: per-admission status alongside the digest list.
      const base={effectDigest,observations:sortedRows.map(r=>r.admissionDigest),
        observationStatus:sortedRows.map(r=>({admissionDigest:r.admissionDigest,status:r.status,verdictStatus:r.verdictStatus,withdrawn:r.withdrawn})),
        earned:false,issuanceEnabled:false,postingAuthorized:false};
      const block=reason=>({...base,status:'held',reason,selection:null});
      if(!valid.length){decisions.push({...base,status:pending.length?'pending':'ineligible',reason:pending.length?'verification_or_entitlement_pending':'no_verified_eligible_submission',selection:null});continue;}
      // Coalesce exact artifact + actor aliases only. Alternative actors or versions
      // require an unambiguous earlier interval; never resolve a clock tie by lane or hash.
      const identities=new Map();
      for(const r of [...valid,...aliases]){const g=identities.get(r.identity)??[];g.push(r);identities.set(r.identity,g);}
      const candidates=[...identities.values()].map(g=>({g,from:Math.min(...g.map(x=>x.from)),through:Math.min(...g.map(x=>x.through))}));
      const first=candidates.filter(x=>candidates.every(y=>x===y||x.through<y.from));
      if(first.length!==1){decisions.push(block('submission_order_ambiguous'));continue;}
      const win=first[0];
      if(pending.some(r=>r.from<=win.through)){decisions.push(block('earlier_or_tied_submission_unresolved'));continue;}
      const policyDigest=policyFor(schedule,win.from,win.through);
      if(!policyDigest){decisions.push(block('submission_policy_boundary_unresolved'));continue;}
      // Earliest interval bounds are derived independently; the representative
      // digest is for audit only, not a basis for a different beneficiary.
      const representative=[...win.g].sort((a,b)=>a.through-b.through||a.from-b.from||cmp(a.admissionDigest,b.admissionDigest))[0];
      const selection={actorId:representative.actorId,artifactDigest:representative.artifactDigest,claimDigest:representative.claimDigest,
        targetId:representative.targetId,admittedFrom:win.from,admittedThrough:win.through,policyDigest,
        admissionDigests:win.g.map(r=>r.admissionDigest).sort(),verificationDigests:[...new Set(win.g.map(r=>r.verificationDigest).filter(Boolean))].sort(),
        // Verification is still necessary, but its time is deliberately not a priority key.
        verificationTimes:win.g.map(r=>r.checkedAt).filter(x=>x!==null).sort((a,b)=>a-b),
        verificationContextDigests:[...new Set(win.g.map(r=>r.contextDigest).filter(Boolean))].sort()};
      decisions.push({...base,status:'priority-selected',reason:'earliest_verified_eligible_exact_submission',selection});
    }
    return {status:'complete-priority-review',cutDigest:expectedCutDigest,scopeDigest,decisions,earned:false,issuanceEnabled:false,postingAuthorized:false};
  }catch{return held('malformed_or_out_of_budget_priority_evidence');}
}

// A later cut may discover an earlier eligible submission. It cannot change a
// settled beneficiary automatically; it requires a separately approved correction.
export function comparePreviouslyRecordedPriority(previous,current){
  if(!previous||!current||previous.effectDigest!==current.effectDigest||previous.status!=='priority-selected'||current.status!=='priority-selected')
    return {status:'held',reason:'priority_lineage_unresolved',postingAuthorized:false};
  const a=previous.selection,b=current.selection;
  // Unchanged still returns the current interval and admissions, so the writer can record new evidence as history.
  const latest={admittedFrom:b.admittedFrom,admittedThrough:b.admittedThrough,admissionDigests:b.admissionDigests};
  if(['actorId','artifactDigest','claimDigest','targetId','admittedFrom','admittedThrough','policyDigest'].every(k=>a[k]===b[k]))
    return {status:'unchanged',reason:'existing_priority_preserved',postingAuthorized:false,...latest};
  // An earlier identical copy of the same submission found later: same beneficiary, bytes and policy, every recorded
  // admission still included, interval only earlier. Nobody's recognition moves, so no correction is needed.
  if(['actorId','artifactDigest','claimDigest','targetId','policyDigest'].every(k=>a[k]===b[k])&&
    b.admittedFrom<=a.admittedFrom&&b.admittedThrough<=a.admittedThrough&&a.admissionDigests.every(x=>b.admissionDigests.includes(x)))
    return {status:'unchanged',reason:'existing_priority_preserved_earlier_identical_admission',postingAuthorized:false,...latest};
  return {status:'held',reason:'late_priority_evidence_requires_append_only_correction',postingAuthorized:false};
}
