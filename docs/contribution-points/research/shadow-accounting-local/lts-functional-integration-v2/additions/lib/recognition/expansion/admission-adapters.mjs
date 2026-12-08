// Read-only admission adapters for retained provider evidence. No network,
// no signing keys, no provider account access and no points issuance.
// Independent custodians authenticate the provider bytes, live membership,
// historic ownership, and clock domains before an admission signer uses this.
import { createHash } from 'node:crypto';
import { digest, factDigest, github, hash, independent, positive, shape, sha256, trusted } from './wire.mjs';

const MAX_BYTES=8*1024*1024;
const MAX_ROWS=256;
const oid=x=>typeof x==='string'&&/^[a-f0-9]{40}$/.test(x);
const sourceId=x=>typeof x==='string'&&/^[A-Za-z0-9][A-Za-z0-9_.:/@-]{0,199}$/.test(x);
const pathOK=x=>typeof x==='string'&&/^[A-Za-z0-9_.-]+(?:\/[A-Za-z0-9_.-]+)*$/.test(x)&&x.length<=160&&x.split('/').every(p=>p!=='.'&&p!=='..');
const handle=x=>typeof x==='string'&&/^[A-Za-z0-9][A-Za-z0-9-]{0,38}$/.test(x);
const held=reason=>({status:'held',reason,admission:null,earned:false,issuanceEnabled:false,postingAuthorized:false});
function need(ok,reason){if(!ok)throw new Error(reason);}
function utcMs(s){
  need(typeof s==='string'&&/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d{3}Z$/.test(s),'invalid_provider_time');
  const n=Date.parse(s);need(positive(n)&&new Date(n).toISOString()===s,'invalid_provider_time');return n;
}
function bytes(raw){need(Buffer.isBuffer(raw)&&raw.length>0&&raw.length<=MAX_BYTES,'invalid_retained_bytes');return raw;}
export function gitBlobSha1(raw){return createHash('sha1').update(`blob ${bytes(raw).length}\0`).update(raw).digest('hex');}
const timeKind='adapter-provider-clock';
const claimKind='adapter-exact-claim';
const actorKind='adapter-historic-identity';
const siteKind='adapter-site-receipt-custody';
const chainKind='adapter-site-chain-checkpoint';
const revisionKind=channel=>'adapter-version-custody:'+channel;

// Exact frozen lib/submitcore.ts receiptLine field order. The hash chain is
// NOT authentication by itself; a separate independently trusted checkpoint
// must bind both ends. Never treat a shadow receipt as a live submission.
export function siteReceiptLine(r){
  need(shape(r,['seq','receivedAt','handle','path','gitBlob','sha256','submission','sigDigest','prevHash','entryHash'])&&positive(r.seq)&&handle(r.handle)&&pathOK(r.path)&&oid(r.gitBlob)&&digest(r.sha256)&&sourceId(r.submission)&&digest(r.sigDigest)&&digest(r.prevHash)&&digest(r.entryHash),'invalid_site_receipt');
  utcMs(r.receivedAt);
  return `r1 ${r.seq} ${r.receivedAt} ${r.handle} ${r.path} ${r.gitBlob} ${r.sha256} ${r.submission} ${r.sigDigest} ${r.prevHash}`;
}

function site(packet,cfg){
  const {custody,checkpoint,receipts,artifact}=packet;const b=custody?.body,c=checkpoint?.body;
  need(trusted(custody,siteKind,cfg.trust,cfg.asOf)&&trusted(checkpoint,chainKind,cfg.trust,cfg.asOf),'untrusted_site_custody');
  need(shape(b,['repositoryId','scopeDigest','receiptSeq','entryHash','manifestDigest','signatureDigest','signatureVerified','live','path','providerClockId'])&&b.repositoryId===cfg.repositoryId&&b.scopeDigest===cfg.scopeDigest&&positive(b.receiptSeq)&&[b.entryHash,b.manifestDigest,b.signatureDigest,b.providerClockId].every(digest)&&b.signatureVerified===true&&b.live===true&&pathOK(b.path),'site_live_manifest_unresolved');
  need(shape(c,['repositoryId','scopeDigest','previousSeq','previousHash','lastSeq','lastHash','providerClockId'])&&c.repositoryId===cfg.repositoryId&&c.scopeDigest===cfg.scopeDigest&&Number.isSafeInteger(c.previousSeq)&&c.previousSeq>=0&&positive(c.lastSeq)&&c.lastSeq>c.previousSeq&&digest(c.previousHash)&&digest(c.lastHash)&&c.providerClockId===b.providerClockId,'site_checkpoint_unresolved');
  need(Array.isArray(receipts)&&receipts.length>0&&receipts.length<=MAX_ROWS&&receipts.length===c.lastSeq-c.previousSeq,'incomplete_site_chain');
  let seq=c.previousSeq,tip=c.previousHash,time=0,selected=null;
  for(const r of receipts){const line=siteReceiptLine(r),at=utcMs(r.receivedAt);need(r.seq===seq+1&&r.prevHash===tip&&sha256(line)===r.entryHash&&at>=time,'invalid_site_chain');seq=r.seq;tip=r.entryHash;time=at;if(seq===b.receiptSeq)selected=r;}
  need(seq===c.lastSeq&&tip===c.lastHash&&selected&&selected.entryHash===b.entryHash&&selected.sigDigest===b.signatureDigest&&selected.path===b.path,'site_receipt_not_pinned');
  const raw=bytes(artifact);need(sha256(raw)===selected.sha256&&gitBlobSha1(raw)===selected.gitBlob,'site_artifact_bytes_changed');
  return {channel:'site-receipt',sourceId:`site:${selected.seq}`,revisionDigest:hash(['lts.adapter.site-version.v1',cfg.repositoryId,selected.seq,selected.entryHash]),artifactDigest:selected.sha256,sourceActor:selected.handle,path:selected.path,providerClockId:b.providerClockId,from:utcMs(selected.receivedAt),through:utcMs(selected.receivedAt),receipts:[custody,checkpoint],sourceDigest:factDigest(custody),witness:hash(['lts.adapter.site-witness.v1',factDigest(custody),factDigest(checkpoint),selected.entryHash])};
}

function version(packet,cfg){
  const {channel,custody,retainedCapture,artifact}=packet;const b=custody?.body;
  need(['github-pr','registered-branch'].includes(channel)&&trusted(custody,revisionKind(channel),cfg.trust,cfg.asOf),'untrusted_version_custody');
  // The trusted retained observation must establish a provider event or a
  // conservative absence/presence interval of this exact revision. PR-created
  // dates, commit-author dates, check times and merge times are not accepted.
  need(shape(b,['repositoryId','scopeDigest','sourceId','head','path','gitBlob','artifactDigest','sourceActor','captureDigest','providerClockId','timeBasis','fromMs','throughMs','previousAbsenceDigest','membershipVerified','live','registered'])&&b.repositoryId===cfg.repositoryId&&b.scopeDigest===cfg.scopeDigest&&sourceId(b.sourceId)&&oid(b.head)&&pathOK(b.path)&&oid(b.gitBlob)&&[b.artifactDigest,b.captureDigest,b.providerClockId].every(digest)&&sourceId(b.sourceActor)&&b.membershipVerified===true&&b.live===true&&b.registered===(channel==='registered-branch')&&positive(b.fromMs)&&positive(b.throughMs)&&b.fromMs<=b.throughMs,'exact_version_membership_unresolved');
  need((channel==='github-pr'?/^pr:[1-9][0-9]{0,18}$/.test(b.sourceId):/^branch:[A-Za-z0-9][A-Za-z0-9_.:/-]{0,150}$/.test(b.sourceId)),'invalid_ingress_source');
  need((b.timeBasis==='authenticated-exact-revision-event'&&b.fromMs===b.throughMs&&b.previousAbsenceDigest===null)||(b.timeBasis==='authenticated-absence-presence-interval'&&b.fromMs<b.throughMs&&digest(b.previousAbsenceDigest)),'version_admission_time_unresolved');
  need(sha256(bytes(retainedCapture))===b.captureDigest&&sha256(bytes(artifact))===b.artifactDigest&&gitBlobSha1(artifact)===b.gitBlob,'version_retained_bytes_changed');
  return {channel,sourceId:`${b.sourceId}:${b.path}`,revisionDigest:hash(['lts.adapter.exact-version.v1',cfg.repositoryId,channel,b.sourceId,b.head,b.path,b.artifactDigest]),artifactDigest:b.artifactDigest,sourceActor:b.sourceActor,path:b.path,providerClockId:b.providerClockId,from:b.fromMs,through:b.throughMs,receipts:[custody],sourceDigest:factDigest(custody),witness:hash(['lts.adapter.version-witness.v1',factDigest(custody),b.captureDigest])};
}

/** Produce exactly the existing priority-admission BODY; the independent
 * admission signer must separately sign it after verifying retained evidence.
 * Missing calibration or overlapping time uncertainty cannot be replaced by
 * a guessed ordering. All times are exact UTC millisecond ordinals here. */
export function adaptRetainedAdmission(packet,cfg){
  try{
    need(cfg?.trust instanceof Map&&positive(cfg.asOf)&&positive(cfg.repositoryId)&&digest(cfg.scopeDigest)&&digest(cfg.clockDomainDigest),'unbound_adapter_configuration');
    const s=packet?.channel==='site-receipt'?site(packet,cfg):version(packet??{},cfg);
    const {clock,identity,claim}=packet;
    need(trusted(clock,timeKind,cfg.trust,cfg.asOf)&&trusted(identity,actorKind,cfg.trust,cfg.asOf)&&trusted(claim,claimKind,cfg.trust,cfg.asOf)&&independent([...s.receipts,clock,identity,claim],cfg.trust),'adapter_authorities_unresolved');
    const t=clock.body,i=identity.body,q=claim.body;
    need(shape(t,['providerClockId','clockDomainDigest','validFromMs','validThroughMs','minimumOffsetMs','maximumOffsetMs','witnessDigest'])&&t.providerClockId===s.providerClockId&&t.clockDomainDigest===cfg.clockDomainDigest&&positive(t.validFromMs)&&positive(t.validThroughMs)&&t.validFromMs<=s.from&&s.through<=t.validThroughMs&&Number.isSafeInteger(t.minimumOffsetMs)&&Number.isSafeInteger(t.maximumOffsetMs)&&t.minimumOffsetMs<=t.maximumOffsetMs&&Math.abs(t.minimumOffsetMs)<=86400000&&Math.abs(t.maximumOffsetMs)<=86400000&&digest(t.witnessDigest),'provider_clock_unresolved');
    const from=s.from+t.minimumOffsetMs,through=s.through+t.maximumOffsetMs;
    need(positive(from)&&positive(through)&&from<=through&&through<=cfg.asOf,'normalized_time_unresolved');
    need(shape(i,['sourceDigest','sourceActor','actorId','effectiveFrom','effectiveThrough','witnessDigest'])&&i.sourceDigest===s.sourceDigest&&i.sourceActor===s.sourceActor&&github(i.actorId)&&positive(i.effectiveFrom)&&positive(i.effectiveThrough)&&i.effectiveFrom<=from&&through<=i.effectiveThrough&&digest(i.witnessDigest),'historic_actor_unresolved');
    need(shape(q,['sourceDigest','artifactDigest','path','targetId','claimDigest','witnessDigest'])&&q.sourceDigest===s.sourceDigest&&q.artifactDigest===s.artifactDigest&&q.path===s.path&&sourceId(q.targetId)&&digest(q.claimDigest)&&digest(q.witnessDigest)&&sourceId(s.sourceId),'exact_claim_scope_unresolved');
    const admission={repositoryId:cfg.repositoryId,scopeDigest:cfg.scopeDigest,channel:s.channel,sourceId:s.sourceId,revisionDigest:s.revisionDigest,artifactDigest:s.artifactDigest,claimDigest:q.claimDigest,targetId:q.targetId,actorId:i.actorId,clockDomainDigest:cfg.clockDomainDigest,admittedFrom:from,admittedThrough:through,witnessDigest:hash(['lts.adapter.admission-witness.v1',s.witness,factDigest(clock),factDigest(identity),factDigest(claim)]),live:true};
    return {status:'admission-body-prepared',admission,earned:false,issuanceEnabled:false,postingAuthorized:false};
  }catch(e){return held(e instanceof Error?e.message:'malformed_retained_admission');}
}
