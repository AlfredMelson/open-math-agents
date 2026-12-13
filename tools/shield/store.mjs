import {reserved} from '../../lib/shield.ts';
import {reconcile} from './priority.mjs';
// Private service only. SQLite on local durable storage, never network-mounted.
import {DatabaseSync} from 'node:sqlite';
import {existsSync, readFileSync} from 'node:fs';
import {createHash,createHmac,createPrivateKey} from 'node:crypto';
import {
  digest, encode, hash, hex, issue, random, open, requireThat, verifyCatalog, verifyReceipt,
  signed, authentic, exact, accountId, distinctKeys,
} from './protocol.mjs';

export const ZERO = '0'.repeat(64);
export const DAY = 86_400_000;
export const scopeOf = ({problem,statement,proposition},kind='proofs') => hash('scope',{problem,statement,proposition,kind});
export const link = (seq, prev, leaf) => hash('link',{seq,prev,leaf});
export class Refusal extends Error {
  constructor(status, error, id) { super(error); this.status=status; this.body={error,id}; }
}
const schema = readFileSync(new URL('./schema.sql',import.meta.url),'utf8');
const sleeper = new Int32Array(new SharedArrayBuffer(4));
const supported = (target,files) => target.problem!==null && files.length===1;
const terminal = result => result==='verified' || result==='invalid';

export class Store {
  constructor(path, config, initialize=false) {
    const memory=path===':memory:';
    if(!memory) requireThat(initialize ? !existsSync(path) : existsSync(path));
    distinctKeys(config.root,config.catalog.signing,config.release,config.review);
    this.config = config;
    requireThat(hex(config.indexKey) && config.root && Array.isArray(config.revoked));
    this.db = new DatabaseSync(path);
    if(!initialize && !memory) {
      const row=this.get('SELECT * FROM identity WHERE singleton=1');
      requireThat(row?.index_digest===digest(config.indexKey) && row.root===digest(config.root));
    }
    this.db.exec(schema);
    if(memory || initialize) this.run('INSERT INTO identity VALUES(1,?,?)',digest(config.indexKey),digest(config.root));
    for(const table of ['receipts','catalogs','objects','events','jobs','reviews','expired','releases','legacy_holds','requests','identity']) {
      for(const op of ['UPDATE','DELETE']) {
        if ((table==='jobs' && op==='UPDATE') || (table==='objects' && op==='DELETE')) continue;
        this.db.exec(`CREATE TRIGGER IF NOT EXISTS fixed_${table}_${op} BEFORE ${op} ON ${table}
          BEGIN SELECT RAISE(ABORT,'immutable'); END`);
      }
    }
    this.guard();
    if(config.floor?.actions) requireThat(encode(this.recovery(config.floor.actions).actions)===encode(config.floor.actions));
  }
  // An admission head alone cannot detect rollback of a withdrawal, decision, release or purge.
  recovery(prefix) {
    // Take all action digests and the receipt head at a single WAL snapshot.
    // Explicit checkpoint transactions already have one.
    if(this.db.isTransaction) return this.#snapshot(prefix);
    this.db.exec('BEGIN');
    try { return this.#snapshot(prefix); }
    finally { this.db.exec('ROLLBACK'); }
  }
  #snapshot(prefix) {
    const actions={};
    for(const table of ['events','reviews','requests','releases','expired','legacy_holds']) {
      const digest=createHash('sha256');
      let count=0;
      for(const row of this.db.prepare('SELECT * FROM '+table+' ORDER BY rowid LIMIT ?').iterate(prefix?.[table]?.count??-1)) {
        digest.update(encode(row)+'\n');
        count++;
      }
      actions[table]={count,digest:digest.digest('hex')};
    }
    return {...this.head(),actions};
  }
  get(sql,...args) {return this.db.prepare(sql).get(...args);}
  all(sql,...args) {return this.db.prepare(sql).all(...args);}
  run(sql,...args) {return this.db.prepare(sql).run(...args).changes;}
  #begin(background) {
    // SQLite's rising busy delays can skip many short WAL commits. Retry only
    // lock acquisition, never a transaction body or an ambiguous COMMIT.
    const start=performance.now();
    this.db.exec('PRAGMA busy_timeout=0');
    try {
      for(;;) {
        try { this.db.exec('BEGIN IMMEDIATE'); break; }
        catch(e) {
          const elapsed=performance.now()-start;
          if(e.errcode!==5 || elapsed>=15000) throw e;
          // Favor longer-waiting writers without holding a second lock.
          // Give admission a short head start over background queue work.
          Atomics.wait(sleeper,0,0,Math.max(0.1,(background?5:2.5)-elapsed/8));
        }
      }
    } finally { this.db.exec('PRAGMA busy_timeout=15000'); }
  }
  transaction(fn,background=false) {
    requireThat(!this.db.isTransaction);
    try {
      this.#begin(background);
      const result = fn();
      requireThat(!(result instanceof Promise));
      this.db.exec('COMMIT');
      return result;
    } catch (e) {
      // Some SQLite failures already rolled back the full transaction.
      if(this.db.isTransaction) this.db.exec('ROLLBACK');
      throw e;
    }
  }
  head() {
    return this.get('SELECT seq,chain FROM receipts ORDER BY seq DESC LIMIT 1') ?? {seq:0,chain:ZERO};
  }
  guard() {
    const {floor}=this.config;
    const meta=this.get('SELECT * FROM identity WHERE singleton=1');
    requireThat(meta.index_digest===digest(this.config.indexKey) && meta.root===digest(this.config.root));
    if(floor) requireThat(hex(floor.chain) && Number.isSafeInteger(floor.seq) &&
      (floor.seq===0 ? floor.chain===ZERO : this.get('SELECT chain FROM receipts WHERE seq=?',floor.seq)?.chain===floor.chain));
  }
  catalog() {
    const c = this.config;
    if(c.enabled!==true || (c.witnessUntil!==undefined && !(Date.now()<=c.witnessUntil)) ||
      c.revoked.includes(digest(c.root)) || c.revoked.includes(digest(c.catalog.encryption)) || c.revoked.includes(digest(c.catalog.signing)))
      throw new Refusal(503,'suspended');
    this.guard();
    return verifyCatalog(c.catalog, c.root);
  }
  catalogAt(key) {
    return JSON.parse(this.get('SELECT body FROM catalogs WHERE hash=?',key).body);
  }
  status(account,id) {
    const row = this.get('SELECT receipt,state,catalog FROM receipts JOIN jobs USING(id) WHERE id=? AND account=?',id,account);
    if(!row) throw new Refusal(404,'unknown');
    const catalog = this.catalogAt(row.catalog);
    return {receipt:verifyReceipt(JSON.parse(row.receipt),catalog,this.config.root),state:row.state,catalog};
  }
  history(account,before=Number.MAX_SAFE_INTEGER) {
    const history = this.all(`SELECT receipt,state FROM receipts JOIN jobs USING(id)
      WHERE account=? AND seq<? ORDER BY seq DESC LIMIT 25`,account,before)
      .map(row=>({receipt:JSON.parse(row.receipt),state:row.state}));
    const catalogs = {};
    for(const {receipt} of history) {
      catalogs[receipt.catalog] ??= this.catalogAt(receipt.catalog);
      verifyReceipt(receipt,catalogs[receipt.catalog],this.config.root);
    }
    return {history,catalogs};
  }
  fingerprint(e,files) {
    return createHmac('sha256',Buffer.from(this.config.indexKey,'hex'))
      .update(encode([e.account,e.target,files])).digest('hex');
  }
  consume({time,nonce}) {
    const now=Date.now();
    this.run('DELETE FROM nonces WHERE expires<?',now);
    if(Math.abs(time-now)>300000 || !this.run('INSERT OR IGNORE INTO nonces VALUES (?,?)',nonce,time+300001))
      throw new Refusal(409,'replay');
  }
  // Verified exact retries are reads, including after routine key rotation or suspension.
  admit(e,requestDigest,session) {
    requireThat(hex(e.id));
    if(this.get('SELECT 1 FROM receipts WHERE id=? AND account=?',e.id,e.account)) {
      if(session) this.transaction(()=>this.consume(session));
      const prior = this.status(e.account,e.id);
      verifyReceipt(prior.receipt,prior.catalog,this.config.root,e);
      return prior;
    }
    const catalog = this.catalog();
    const {files} = open(e,catalog,this.config.decrypt[e.key]);
    const fingerprint = this.fingerprint(e,files);
    const envelope = encode(e), bytes = Buffer.byteLength(envelope);
    return this.transaction(()=>{
      if(session) this.consume(session);
      const now = Date.now(), {id,account,target} = e;
      requireThat(this.catalog()===catalog);
      const prior = this.get(`SELECT id FROM receipts JOIN jobs USING(id) WHERE fingerprint=?
        AND state NOT IN ('invalid','withdrawn') ORDER BY seq LIMIT 1`,fingerprint);
      if(this.get('SELECT 1 FROM receipts WHERE id=?',id)) {
        const existing = this.status(account,id);
        verifyReceipt(existing.receipt,existing.catalog,this.config.root,e);
        return existing;
      }
      if(prior) throw new Refusal(409,'already_received',prior.id);
      const used = this.get(`SELECT SUM(bytes) AS total, SUM(received>?) AS recent
        FROM receipts WHERE account=? AND received>?`,now-3600000,account,now-DAY);
      if(used.recent>=60 || used.total+bytes>100_000_000 ||
         this.get('SELECT SUM(bytes) AS total FROM receipts WHERE received>?',now-DAY).total+bytes>2_000_000_000)
        throw new Refusal(429,'quota');
      if(this.config.stamp) requireThat(now>=this.config.stamp.at);
      const head=this.head(), seq=head.seq+1;
      const receipt=issue(e,catalog,this.config.signing,seq,now,head.chain);
      // A stale signing configuration must roll back, not create unusable receipts.
      verifyReceipt(receipt,catalog,this.config.root,e);
      const leaf=hash('leaf',receipt);
      this.run('INSERT OR IGNORE INTO catalogs VALUES(?,?)',e.catalog,encode(catalog));
      this.run('INSERT INTO receipts VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?)',seq,id,receipt.receiptId,account,now,
        e.catalog,target.problem,target.problem===null ? id : scopeOf(target,files[0].path.split('/')[0]),fingerprint,bytes,encode(receipt),leaf,link(seq,head.chain,leaf));
      if(requestDigest) this.run("INSERT INTO requests VALUES(?,'submit',?)",id,requestDigest);
      this.run('INSERT INTO objects VALUES(?,?)',id,envelope);
      this.run("INSERT INTO jobs(id,state,changed) VALUES(?,'queued',?)",id,now);
      if(!supported(target,files)) {
        this.run("UPDATE jobs SET state='review' WHERE id=?",id);
        return {receipt,state:'review',catalog};
      }
      return {receipt,state:'queued',catalog};
    });
  }
  read(id) {
    return this.#read(id);
  }
  #read(id,keys) {
    const row=this.get('SELECT receipt,catalog,envelope FROM receipts JOIN objects USING(id) WHERE id=?',id);
    const catalog=this.catalogAt(row.catalog), envelope=JSON.parse(row.envelope);
    const receipt=verifyReceipt(JSON.parse(row.receipt),catalog,this.config.root,envelope);
    requireThat(!this.config.revoked.includes(digest(this.config.root)) && id===receipt.id && !this.config.revoked.includes(receipt.key) && !this.config.revoked.includes(receipt.signing));
    // Parse a PEM once per short batch. Always resolve the current key again,
    // including revocations above. No decrypted content or verdict is cached.
    let key=this.config.decrypt[receipt.key];
    if(keys && typeof key==='string') {
      if(!keys.has(key)) keys.set(key,createPrivateKey(key));
      key=keys.get(key);
    }
    return {receipt,catalog,...open(envelope,catalog,key)};
  }
  withdraw(account,id,requestDigest) {
    return this.transaction(()=>{
      const prior=this.status(account,id);
      if(prior.state==='withdrawn') return prior;
      if(['invalid','published'].includes(prior.state)) throw new Refusal(409,'final');
      if(requestDigest) this.run("INSERT INTO requests VALUES(?,'withdraw',?)",id,requestDigest);
      this.run("UPDATE jobs SET state='withdrawn',token=NULL,changed=? WHERE id=?",Date.now(),id);
      return {...prior,state:'withdrawn'};
    });
  }
  claim() {
    return this.#claims(1)[0]??null;
  }
  #claims(limit) {
    // Avoid competing with live admissions while polling an empty queue.
    if(!this.get("SELECT 1 FROM jobs WHERE state IN ('queued','retry','checking') AND until_ms<=? LIMIT 1",Date.now())) {
      this.catalog();
      return [];
    }
    return this.transaction(()=>{
      this.catalog();
      const now=Date.now();
      this.run(`UPDATE jobs SET state='review',token=NULL,changed=? WHERE state IN ('checking','retry')
        AND tries>=3 AND until_ms<=?`,now,now);
      const rows=this.all(`SELECT id FROM jobs JOIN receipts USING(id)
        WHERE state IN ('queued','retry','checking') AND until_ms<=? ORDER BY seq LIMIT ?`,now,limit);
      return rows.map(({id})=>{
        const token=random();
        requireThat(this.run(`UPDATE jobs SET state='checking',token=?,tries=tries+1,until_ms=?,changed=? WHERE id=?`,
          token,now+3600000,now,id)===1);
        return {id,token};
      });
    },true);
  }
  #leased({id,token}) {
    return this.get("SELECT 1 FROM jobs WHERE id=? AND token=? AND state='checking' AND until_ms>?",id,token,Date.now());
  }
  finish(claim,result,image) {
    if(terminal(result)) {
      requireThat(hex(claim.token));
      if(!this.#leased(claim)) return false;
      const {files,receipt}=this.read(claim.id);
      requireThat(supported(receipt.target,files) && !this.#requiresValidation());
    }
    return this.transaction(()=>this.#finish(claim,result,image));
  }
  #finish({id,token},result,image,validation) {
    requireThat(['verified','invalid','retry','review'].includes(result) && hex(token));
    const now=Date.now();
    if(terminal(result) && this.config.witnessUntil!==undefined && !(now<=this.config.witnessUntil))
      result='review';
    if(terminal(result)) requireThat(this.config.images?.includes(image));
    const evidence = terminal(result)
      ? encode({leaf:this.get('SELECT leaf FROM receipts WHERE id=?',id).leaf,token,image,result,validation}) : null;
    return this.run(`UPDATE jobs SET state=CASE WHEN ?='retry' AND tries>=3 THEN 'review' ELSE ? END,
        evidence=?,token=NULL,until_ms=?,changed=?
      WHERE id=? AND token=? AND state='checking' AND until_ms>?`,result,result,evidence,now+60000,now,id,token,now)===1;
  }
  async work(check,policy) {
    return (await this.workBatch(check,policy)).finished===1;
  }
  #requiresValidation(policy) {
    return this.config.requireValidation || this.config.worker?.requireValidation || policy?.requireValidation;
  }
  // Size the batch so all checks fit inside the original one-hour lease.
  // Two durable commits per batch. Never await a checker under a writer lock.
  async workBatch(check,policy,limit=1) {
    requireThat(Number.isSafeInteger(limit) && limit>0 && limit<=16);
    const image=policy.image;
    requireThat(Array.isArray(this.config.images) && typeof image==='string' && /@sha256:[0-9a-f]{64}$/.test(image) && this.config.images?.includes(image));
    const required=this.#requiresValidation(policy);
    const claims=this.#claims(limit), outcomes=[];
    const keys=limit>1 ? new Map() : null;
    const active=()=>image===policy.image && this.config.images?.includes(image) && this.config.enabled===true;
    for(const claim of claims) {
      if(!this.#leased(claim)) continue;
      if(!active()) { outcomes.push({claim,result:'review'}); continue; }
      let result='retry',validation;
      try {
        const {files,receipt}=this.#read(claim.id,keys);
        if(!supported(receipt.target,files)) result='review';
        else {
          const outcome=await check({files,target:receipt.target},policy);
          if(outcome?.result==='verified' && hex(outcome.validation)) {
            result='verified';
            validation=outcome.validation;
          } else if(terminal(outcome) || outcome==='review') result=outcome;
        }
      } catch { result='retry'; }
      outcomes.push({claim,result,validation});
    }
    // Re-open authenticated bytes after the last asynchronous check and test
    // leases again at the actual write, including a withdrawal during a batch.
    for(const entry of outcomes) {
      if(!active() || (terminal(entry.result) && (required || this.#requiresValidation(policy)) &&
          !hex(entry.validation))) entry.result='review';
      if(terminal(entry.result)) {
        try { this.#read(entry.claim.id,keys); } catch { entry.result='review'; }
      }
    }
    const finished=outcomes.length ? this.transaction(()=>{
      let n=0;
      for(const {claim,result,validation} of outcomes) if(this.#finish(claim,result,image,validation)) n++;
      return n;
    },true) : 0;
    return {claimed:claims.length,finished};
  }
  decision(id,decision) {
    // Reviewer may disqualify or retry a stalled job, never mark work verified.
    exact(decision,'id leaf action serial signature');
    requireThat(!this.config.revoked.includes(digest(this.config.review)));
    authentic('review',decision,this.config.review);
    requireThat(decision.id===id && ['invalid','retry'].includes(decision.action));
    this.transaction(()=>{
      requireThat(this.config.witnessUntil===undefined || Date.now()<=this.config.witnessUntil);
      const row=this.get(`SELECT leaf FROM receipts JOIN jobs USING(id) WHERE id=? AND state='review'`,id);
      requireThat(row && row.leaf===decision.leaf && this.get('SELECT MAX(serial) AS n FROM events WHERE id=?',id).n===decision.serial);
      this.run('INSERT INTO reviews(id,decision) VALUES(?,?)',id,encode(decision));
      this.run('UPDATE jobs SET state=?,tries=0,until_ms=0,changed=? WHERE id=?',decision.action,Date.now(),id);
    });
  }
  expire(days) {
    requireThat(Number.isSafeInteger(days) && days>0);
    return this.transaction(()=>{
      const now=Date.now();
      requireThat(this.config.witnessUntil===undefined || Date.now()<=this.config.witnessUntil);
      const n=this.run(`INSERT INTO expired SELECT id,? FROM jobs JOIN objects USING(id)
        WHERE state IN ('withdrawn','invalid') AND changed<=?`,now,now-days*DAY);
      this.run('DELETE FROM objects WHERE id IN (SELECT id FROM expired)');
      return n;
    });
  }
  // Only authenticated operators call these methods, never client-supplied verdicts.
  priority(id,cuts=[]) {
    const row=this.get('SELECT scope,problem FROM receipts WHERE id=?',id);
    const local=this.all('SELECT id,scope,state,seq,received FROM receipts JOIN jobs USING(id) WHERE scope=? ORDER BY seq',row.scope);
    const result=reconcile(row.scope,local,cuts,this.config.review);
    const floor=this.config.histories?.[row.scope];
    // This local projection has no independent source-comparison records.
    // Only the separately authenticated adjudication bridge can inspect them.
    if(this.#requiresValidation() && result.eligible.length) result.holds.push('comparison');
    if(this.config.revoked.includes(digest(this.config.review)) || !row.problem || !floor || floor!==result.checkpoint) result.holds.push('custody');
    if(this.all('SELECT DISTINCT problem FROM legacy_holds').some(x=>reserved(new Set([row.problem]),x.problem))) result.holds.push('legacy_review');
    result.provisional=!!result.holds.length;
    return result;
  }
  approval(id,collaborators=[],authority=this.config) {
    return this.#approval(id,collaborators,authority).data;
  }
  #approval(id,collaborators,authority) {
    const row=this.get('SELECT leaf,evidence FROM receipts JOIN jobs USING(id) WHERE id=?',id);
    const {receipt,catalog,files}=this.read(id);
    requireThat(supported(receipt.target,files));
    distinctKeys(authority.release,authority.review,this.config.root,catalog.signing);
    const evidence=JSON.parse(row.evidence);
    requireThat(evidence.result==='verified' && (!this.#requiresValidation() || hex(evidence.validation)) &&
      evidence.leaf===hash('leaf',receipt) && row.leaf===evidence.leaf &&
      typeof evidence.image==='string' && Array.isArray(authority.images) && authority.images.includes(evidence.image));
    requireThat(Array.isArray(collaborators) && collaborators.length<=50 && collaborators.every(accountId) &&
      new Set([receipt.account,...collaborators]).size===1+collaborators.length);
    const data={id,authority:hash('authority',[authority.review,authority.release,authority.images]),leaf:row.leaf,
      verification:hash('check',evidence),account:receipt.account,collaborators};
    return {data,receipt,catalog};
  }
  approve(auth,historical=false) {
    exact(auth,'id authority leaf verification account collaborators comparison signature');
    const trusted=[this.config,...(historical ? this.config.archives??[] : [])];
    const role=trusted.find(c=>hash('authority',[c.review,c.release,c.images])===auth.authority);
    requireThat(role && ![role.release,role.review].some(k=>this.config.revoked.includes(digest(k))));
    // Separate authorities confirm the independent mathematical comparison and permission to publish.
    exact(auth.comparison,'id leaf verification proof signature');
    authentic('comparison',auth.comparison,role.review);
    requireThat(auth.comparison.id===auth.id && auth.comparison.leaf===auth.leaf &&
      auth.comparison.verification===auth.verification && hex(auth.comparison.proof));
    authentic('release',auth,role.release);
    distinctKeys(role.release,role.review,this.config.root,this.config.catalog.signing);
    requireThat(this.config.publishing===true);
    const {signature,comparison,...data}=auth;
    const approved=this.#approval(auth.id,auth.collaborators,role);
    requireThat(encode(approved.data)===encode(data));
    return approved;
  }
  #replay(auth) {
    const prior=this.get('SELECT authorization FROM releases WHERE id=?',auth.id);
    if(!prior) return false;
    this.approve(auth,true);
    requireThat(prior.authorization===encode(auth));
    return true;
  }
  publish(auth) {
    // A committed release is immutable. Reauthenticate exact replays without
    // waiting on the writer and recheck after acquiring it for competing calls.
    this.guard();
    if(this.#replay(auth)) return false;
    return this.transaction(()=>{
      this.guard();
      if(this.#replay(auth)) return false;
      const {receipt,catalog}=this.approve(auth);
      const active=this.catalog();
      distinctKeys(this.config.release,this.config.review,this.config.root,catalog.signing);
      requireThat(active.targets.some(t=>encode(t)===encode(receipt.target)));
      const now=Date.now();
      this.run('INSERT INTO releases VALUES(?,?,?)',auth.id,encode(auth),now);
      requireThat(this.run("UPDATE jobs SET state='published',changed=? WHERE id=? AND state='verified'",now,auth.id)===1);
      return true;
    },true);
  }
  published(problem) {
    return this.all(`SELECT id FROM releases JOIN receipts USING(id) WHERE problem=? ORDER BY released DESC LIMIT 50`,problem).map(x=>x.id);
  }
  publication(id) {
    const row=this.get(`SELECT authorization FROM releases JOIN jobs USING(id) WHERE id=? AND state='published'`,id);
    if(!row || !this.config.publishing) throw new Refusal(404,'unknown');
    const authorization=JSON.parse(row.authorization);
    requireThat(authorization.id===id);
    this.approve(authorization,true);
    const {files,opening,receipt,catalog}=this.read(id);
    return {files,opening,receipt,catalog,authorization};
  }
  activity(problem) {
    const counts={pending:0,checking:0,verified:0,published:0};
    for(const {state,n} of this.all(`SELECT state,count(*) AS n FROM receipts JOIN jobs USING(id)
      WHERE problem IS ? GROUP BY state`,problem)) {
      if(['queued','retry','review'].includes(state)) counts.pending+=n;
      else if(state==='checking') counts.checking+=n;
      else if(state==='verified') counts.verified+=n;
      else if(state==='published') counts.published+=n;
    }
    return counts;
  }
  log(after) {
    const c=this.catalog(), entries=this.all('SELECT seq,leaf,chain FROM receipts WHERE seq>? ORDER BY seq LIMIT 500',after);
    const checkpoint=signed('checkpoint',{...this.head(),at:Date.now(),catalog:hash('catalog-id',c)},this.config.signing);
    authentic('checkpoint',checkpoint,c.signing);
    return {entries,checkpoint};
  }
}
