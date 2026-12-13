// Private offline bridge. The existing adjudicator, pinned by its operator, is
// the only component that can select an effect. No scores or write credentials.
import {DatabaseSync} from 'node:sqlite';
import {reserved} from '../../lib/shield.ts';
import {authentic,digest,distinctKeys,encode,exact,hash,hex,requireThat} from './protocol.mjs';
import {link,scopeOf,ZERO} from './store.mjs';
import {REVIEW_MS} from './priority.mjs';
import {policyId} from './witness.mjs';

export const channels=Object.freeze(['github-pr','registered-branch','shield','site-receipt']);
const positive=x=>Number.isSafeInteger(x) && x>0;
const held=reason=>({status:'held',reason,postingAuthorized:false});
const verified=state=>state==='published'||state==='verified';
const needsValidation=c=>!!(c.requireValidation || c.worker?.requireValidation);

// Convert a verified opening into an UNSIGNED private input for the existing
// ingress signer. Local counters never double as provider clocks. Include the
// exact root path and all support files, never their plaintext in the output.
export function protectedCensus(store,scope,policy) {
  const {repositoryId,clockDomainDigest,uncertaintyMs}=policy;
  requireThat(hex(scope) && positive(repositoryId) && hex(clockDomainDigest) &&
    positive(uncertaintyMs) && uncertaintyMs>=60_000);
  store.guard();
  const local=store.all(`SELECT receipts.id,account,seq,received,problem,leaf,chain,state,evidence
    FROM receipts LEFT JOIN jobs USING(id) WHERE scope=? ORDER BY seq`,scope);
  requireThat(local.length>0);
  return local.map(row=>{
    const {receipt:r,files,catalog}=store.read(row.id);
    distinctKeys(store.config.review,store.config.release,store.config.root,catalog.signing);
    const kind=files[0].path.split('/')[0];
    requireThat(row.problem && row.problem===r.target.problem && scopeOf(r.target,kind)===scope &&
      row.seq===r.seq && row.account===r.account && row.received===r.received &&
      row.leaf===hash('leaf',r) && row.chain===link(row.seq,r.prev,row.leaf) &&
      positive(row.received-uncertaintyMs) && positive(row.received+uncertaintyMs) &&
      ['verified','published','queued','checking','retry','review','invalid','withdrawn'].includes(row.state));
    const admission={
      repositoryId,scopeDigest:scope,channel:'shield',sourceId:'shield:'+r.receiptId,
      revisionDigest:row.leaf,artifactDigest:files.length===1 ? digest(files[0].content) : hash('manifest',files),
      claimDigest:hash('claim',{scope,path:files[0].path}),targetId:r.target.problem,
      actorId:'github:'+r.account,clockDomainDigest,admittedFrom:r.received-uncertaintyMs,
      admittedThrough:r.received+uncertaintyMs,witnessDigest:row.chain,live:true,
    };
    const status=verified(row.state)?'verified':row.state==='invalid'?'invalid':'unresolved';
    let verificationDigest=null;
    if(status!=='unresolved') {
      const evidence=JSON.parse(row.evidence);
      // A manual exclusion is not an independent mathematical verdict.
      requireThat(evidence?.result===status && evidence.leaf===row.leaf && hex(evidence.token) &&
        (!needsValidation(store.config) || hex(evidence.validation)) &&
        store.config.images.includes(evidence.image) &&
        store.get('SELECT 1 FROM events WHERE id=? AND attempt=? AND state=? AND evidence=?',
          row.id,evidence.token,status,row.evidence));
      verificationDigest=hash('check',evidence);
    }
    return {admission,status,verificationDigest,withdrawn:row.state==='withdrawn'};
  });
}

// Filing is attested by intake, disposition by a different appeal authority.
// Never replace a job verdict, reset its age, or infer forfeiture on timeout.
export function appealStatus(census,events,policy,now) {
  const {intake,appeal}=policy;
  requireThat(positive(now) && Array.isArray(events));
  distinctKeys(intake,appeal);
  const receipts=new Map(census.map(r=>[r.admission.revisionDigest,r]));
  const open=new Map();
  let prev=ZERO, at=0;
  for(const event of events) {
    exact(event,'prev revision at action evidence signature');
    const {revision,action}=event;
    const row=receipts.get(revision);
    requireThat(row && event.prev===prev && hex(event.evidence) && positive(event.at) &&
      event.at>=at && event.at>=row.admission.admittedFrom+policy.uncertaintyMs && event.at<=now);
    authentic('appeal',event,action==='file'?intake:appeal);
    if(action==='file') {
      requireThat(!open.has(revision));
      open.set(revision,{revision,due:event.at+REVIEW_MS,state:'appeal'});
    } else {
      requireThat(open.has(revision) && ['affirm','request_recheck'].includes(action));
      const current=open.get(revision);
      // Once a fresh check is required, this docket cannot itself certify one.
      // A new independently authenticated verification lineage is needed.
      requireThat(current.state==='appeal');
      if(action==='affirm') {
        open.delete(revision);
      } else {
        requireThat(event.evidence===row.verificationDigest);
        current.state='recheck_required';
      }
    }
    at=event.at;
    prev=hash('appeal-log',event);
  }
  return {head:prev,open:[...open.values()].map(x=>({...x,overdue:x.due<=now}))};
}

// The custodian commits to the complete replay and its trust configuration.
// Operators must pin the latest seal outside the database.
export function reviewCommitment(store,scope,history,events,policy,through) {
  const census=protectedCensus(store,scope,policy);
  const set=new Set([census[0].admission.targetId]);
  const legacy=store.all('SELECT problem,hash FROM legacy_holds ORDER BY hash').filter(x=>reserved(set,x.problem));
  const docket=appealStatus(census,events,policy,through);
  const grants=[...policy.trust].map(([issuer,g])=>[issuer,g.kind,g.validFrom,g.validThrough,g.revokedAt,
    g.publicKey.export({type:'spki',format:'pem'})]).sort(([a],[b])=>a<b?-1:a>b?1:0);
  const rules=hash('rules',[grants,policy.intake,policy.appeal,policy.custodian,policy.expectedScheduleDigest,
    policy.verificationContexts,channels,policyId(store.config),needsValidation(store.config),policy.comparisons??[],
    policy.writerKeys??{}]);
  return {scope,through,rules,census:hash('census',census),history:hash('priority-history',history),docket:docket.head,
    legacy:hash('legacy-holds',legacy),floor:hash('priority-floor',store.recovery())};
}

// A replayed certificate can establish the goal without establishing that it
// came from the admitted source. Require an independent source comparison on
// every terminal verdict, including exclusions, before considering priority.
function comparisonsMatch(store,census,comparisons=[]) {
  const keys=store.config;
  const terminal=census.filter(row=>row.status!=='unresolved');
  if(!Array.isArray(comparisons) || comparisons.length!==terminal.length ||
    keys.revoked.includes(digest(keys.review))) return false;
  const byLeaf=new Map(comparisons.map(item=>[item.leaf,item]));
  return terminal.every(({admission,verificationDigest})=>{
    const leaf=admission.revisionDigest, item=byLeaf.get(leaf);
    if(!item) return false;
    exact(item,'id leaf verification proof signature');
    authentic('comparison',item,keys.review);
    return hex(item.proof) && item.verification===verificationDigest &&
      !!store.get('SELECT 1 FROM receipts WHERE id=? AND leaf=?',item.id,leaf);
  });
}

function coversLocal(census,entries) {
  const all=entries.filter(e=>e.admission.body.channel==='shield');
  const matched=new Map(all.map(e=>[e.admission.body.revisionDigest,e]));
  if(census.length!==all.length || matched.size!==census.length) return false;
  return census.every(({admission,status,verificationDigest,withdrawn})=>{
    const entry=matched.get(admission.revisionDigest);
    return entry && encode(entry.admission.body)===encode(admission) &&
      entry.verdict.body.status===status && entry.verdict.body.verificationDigest===verificationDigest &&
      !!entry.withdrawal===withdrawn;
  });
}

// Do not accept serialized winners. Re-run the configured resolver and its
// authenticated continuity check over every signed cut for every effect.
const validated=new WeakMap();
export function replayReview(store,scope,{history,events,seal},policy,resolver,now=Date.now()) {
  try {
    const writerKeys={...policy.writerKeys};
    requireThat(Object.keys(writerKeys).every(role=>writers.includes(role)));
    const authorities=[policy.intake,policy.appeal,policy.custodian,...Object.values(writerKeys),
      ...[...policy.trust.values()].map(g=>g.publicKey.export({type:'spki',format:'pem'}))];
    distinctKeys(...authorities,store.config.root,store.config.review,
      store.config.release,store.config.catalog.signing);
    requireThat(authorities.every(k=>!store.config.revoked.includes(digest(k))));
    const {signature,...body}=seal;
    authentic('priority-seal',seal,policy.custodian);
    requireThat(positive(now) && positive(body.through) && body.through<=now && now-body.through<=300_000 &&
      policy.current===hash('priority-seal',seal) && history.length>0);
    const observed=reviewCommitment(store,scope,history,events,policy,body.through);
    requireThat(encode(body)===encode(observed));
    if(body.legacy!==hash('legacy-holds',[])) return held('legacy_review');
    const census=protectedCensus(store,scope,policy);
    const docket=appealStatus(census,events,policy,now);
    if(docket.open.length) return {...held('appeal'),docket};
    if(!comparisonsMatch(store,census,policy.comparisons)) return held('source_comparison');
    if(!coversLocal(census,history.at(-1).input.entries)) return held('protected_coverage');
    let prior=new Map(), members=new Map(), previous=0, frontier=0;
    for(const {input,asOf,cutDigest} of history) {
      requireThat(positive(asOf) && asOf>=previous && asOf<=body.through && hex(cutDigest) &&
        positive(input.cut.body.through) && input.cut.body.through>=frontier && input.cut.body.through<=asOf);
      const config={...policy,scopeDigest:scope,asOf,channels:[...channels],expectedCutDigest:cutDigest};
      const review=resolver.resolveSubmissionPriority(input,config);
      if(review.status!=='complete-priority-review' || review.postingAuthorized!==false ||
          review.cutDigest!==cutDigest || review.scopeDigest!==scope) return held('adjudication');
      // Keep every prior admission, including pending and independently useful
      // members for which there was no selection in a previous cut.
      const current=new Map(input.entries.map(e=>[hash('admission',e.admission),e]));
      for(const [id,before] of members) {
        const after=current.get(id);
        if(!after) return held('evidence_loss');
        if(encode(before)===encode(after)) continue;
        if(before.verdict.body.status!=='unresolved' || before.withdrawal ||
            after.verdict.body.status==='unresolved' ||
            ['claimant','effectDigest','relationship','witnessDigest'].some(k=>before.effect.body[k]!==after.effect.body[k]))
          return held('correction_review');
      }
      const decisions=new Map(review.decisions.map(d=>[d.effectDigest,d]));
      requireThat(decisions.size===review.decisions.length && decisions.size>0);
      for(const [effect,d] of prior) {
        const next=decisions.get(effect);
        if(!next || (d.status==='priority-selected' &&
          resolver.reviewPriorityContinuity(d,next).status!=='unchanged')) return held('correction_review');
      }
      prior=decisions;
      members=current;
      previous=asOf;
      frontier=input.cut.body.through;
    }
    const cut=history.at(-1).input.cut.body;
    requireThat(positive(cut.through) && cut.through<=previous && now-cut.through<=300_000);
    const decisions=[];
    for(const [effect,d] of prior) {
      requireThat(hex(effect) && d.postingAuthorized===false);
      let identity=null;
      if(d.status==='priority-selected') {
        const {actorId,artifactDigest,claimDigest,targetId,policyDigest}=d.selection;
        requireThat(typeof actorId==='string' && typeof targetId==='string' && [artifactDigest,claimDigest,policyDigest].every(hex));
        identity=hash('priority-choice',[scope,effect,actorId,artifactDigest,claimDigest,targetId,policyDigest]);
      }
      decisions.push({effect,status:d.status,identity});
    }
    const result={status:'reviewed',decisions,postingAuthorized:false};
    const current=policy.current;
    const active=at=>(store.config.witnessUntil===undefined || at<=store.config.witnessUntil) &&
      [...policy.trust.values()].every(g=>g.validFrom<=at && at<=g.validThrough &&
      (g.revokedAt===null || at<g.revokedAt));
    requireThat(active(now));
    const fresh=()=>current===policy.current && Date.now()-cut.through<=300_000 && active(Math.max(now,Date.now())) &&
      encode(body)===encode(reviewCommitment(store,scope,history,events,policy,body.through));
    validated.set(result,{scope,decisions:structuredClone(decisions),current,fresh,writerKeys});
    return result;
  } catch { return held('authority_or_evidence'); }
}

// Isolated accounting rehearsal. One immutable disposition per semantic effect,
// irrespective of writer, batch order, or retry. A separate acknowledgement
// records each projection. No beneficiary, price, balance or production adapter.
export const writers=Object.freeze(['verdict','ledger','team','site','batch','admin','backfill','correction','external']);
export function rehearsal(db=new DatabaseSync(':memory:')) {
  // For crash/concurrency qualification the test harness may inject an empty
  // disposable SQLite journal. Refuse application stores and unknown layouts.
  const marker=0x53525032;
  requireThat(db instanceof DatabaseSync && !db.isTransaction);
  db.exec('PRAGMA busy_timeout=10000; PRAGMA synchronous=FULL; PRAGMA foreign_keys=ON; BEGIN IMMEDIATE');
  try {
    const tag=db.prepare('PRAGMA application_id').get().application_id;
    requireThat(tag===marker || (!tag && !db.prepare('SELECT 1 FROM sqlite_schema LIMIT 1').get()));
    db.exec(`PRAGMA application_id=${marker};
      CREATE TABLE IF NOT EXISTS cuts(scope TEXT PRIMARY KEY,seal TEXT NOT NULL) STRICT;
      CREATE TABLE IF NOT EXISTS effects(effect TEXT PRIMARY KEY,identity TEXT NOT NULL,scope TEXT REFERENCES cuts) STRICT;
      CREATE TABLE IF NOT EXISTS acknowledgements(effect TEXT REFERENCES effects,writer TEXT,PRIMARY KEY(effect,writer)) STRICT;
      COMMIT;`);
  } catch(e) { db.exec('ROLLBACK'); throw e; }
  const counts=()=>({effects:db.prepare('SELECT COUNT(*) AS n FROM effects').get().n,
    acknowledgements:db.prepare('SELECT COUNT(*) AS n FROM acknowledgements').get().n});
  function apply(result,current,batch) {
    const review=validated.get(result);
    requireThat(review && review.current===current && Array.isArray(batch) && batch.length>0);
    db.exec('BEGIN IMMEDIATE');
    try {
      db.prepare('INSERT OR IGNORE INTO cuts VALUES(?,?)').run(review.scope,current);
      requireThat(db.prepare('SELECT seal FROM cuts WHERE scope=?').get(review.scope).seal===current);
      for(const request of batch) {
        exact(request,'writer effect current identity signature');
        const {writer,effect}=request;
        const item=review.decisions.find(x=>x.effect===effect);
        requireThat(writers.includes(writer) && item && hex(item.identity) &&
          request.identity===item.identity && request.current===current);
        authentic('writer-intent',request,review.writerKeys[writer]);
        db.prepare('INSERT OR IGNORE INTO effects VALUES(?,?,?)').run(effect,item.identity,review.scope);
        const row=db.prepare('SELECT * FROM effects WHERE effect=?').get(effect);
        requireThat(row.identity===item.identity && row.scope===review.scope);
        db.prepare('INSERT OR IGNORE INTO acknowledgements VALUES(?,?)').run(effect,writer);
      }
      requireThat(review.fresh());
      db.exec('COMMIT');
      return counts();
    } catch (e) { db.exec('ROLLBACK'); throw e; }
  }
  return {apply,counts,close:()=>db.close()};
}
