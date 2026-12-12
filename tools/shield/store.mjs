import {reserved} from '../../lib/shield.ts';
import {reconcile} from './priority.mjs';
// Private service only. SQLite on local durable storage, never network-mounted.
import {DatabaseSync} from 'node:sqlite';
import {existsSync, readFileSync} from 'node:fs';
import {createHash,createHmac} from 'node:crypto';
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
  transaction(fn) {
    this.db.exec('BEGIN IMMEDIATE');
    try {
      const result = fn();
      requireThat(!(result instanceof Promise));
      this.db.exec('COMMIT');
      return result;
    } catch (e) { this.db.exec('ROLLBACK'); throw e; }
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
    if(c.enabled!==true || c.revoked.includes(digest(c.root)) || c.revoked.includes(digest(c.catalog.encryption)) || c.revoked.includes(digest(c.catalog.signing)))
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
      return {receipt,state:'queued',catalog};
    });
  }
  read(id) {
    const row=this.get('SELECT receipt,catalog,envelope FROM receipts JOIN objects USING(id) WHERE id=?',id);
    const catalog=this.catalogAt(row.catalog), envelope=JSON.parse(row.envelope);
    const receipt=verifyReceipt(JSON.parse(row.receipt),catalog,this.config.root,envelope);
    requireThat(!this.config.revoked.includes(digest(this.config.root)) && id===receipt.id && !this.config.revoked.includes(receipt.key) && !this.config.revoked.includes(receipt.signing));
    return {receipt,catalog,...open(envelope,catalog,this.config.decrypt[receipt.key])};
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
    return this.transaction(()=>{
      this.catalog();
      const now=Date.now();
      this.run(`UPDATE jobs SET state='review',token=NULL,changed=? WHERE state IN ('checking','retry')
        AND tries>=3 AND until_ms<=?`,now,now);
      const row=this.get(`SELECT id FROM jobs JOIN receipts USING(id)
        WHERE state IN ('queued','retry','checking') AND until_ms<=? ORDER BY seq LIMIT 1`,now);
      if(!row) return null;
      const token=random();
      this.run(`UPDATE jobs SET state='checking',token=?,tries=tries+1,until_ms=?,changed=? WHERE id=?`,
        token,now+3600000,now,row.id);
      return {id:row.id,token};
    });
  }
  finish({id,token},result,image) {
    requireThat(['verified','invalid','retry','review'].includes(result) && hex(token));
    const now=Date.now();
    if(['verified','invalid'].includes(result)) requireThat(this.config.images?.includes(image));
    const evidence = ['verified','invalid'].includes(result)
      ? encode({leaf:this.get('SELECT leaf FROM receipts WHERE id=?',id).leaf,token,image,result}) : null;
    return this.run(`UPDATE jobs SET state=CASE WHEN ?='retry' AND tries>=3 THEN 'review' ELSE ? END,
        evidence=?,token=NULL,until_ms=?,changed=?
      WHERE id=? AND token=? AND state='checking' AND until_ms>?`,result,result,evidence,now+60000,now,id,token,now)===1;
  }
  async work(check,policy) {
    const image=policy.image;
    requireThat(Array.isArray(this.config.images) && typeof image==='string' && /@sha256:[0-9a-f]{64}$/.test(image) && this.config.images?.includes(image));
    const claim=this.claim();
    if(!claim) return false;
    let result='retry';
    try {
      const {files,receipt}=this.read(claim.id);
      result=await check({files,target:receipt.target},policy);
      if(!['verified','invalid','review'].includes(result)) result='retry';
    } catch { result='retry'; }
    if(image!==policy.image || !this.config.images?.includes(image) || !this.config.enabled) result='review';
    if(['verified','invalid'].includes(result)) {
      try { this.read(claim.id); } catch { result='review'; }
    }
    return this.finish(claim,result,image);
  }
  decision(id,decision) {
    // Reviewer may disqualify or retry a stalled job, never mark work verified.
    exact(decision,'id leaf action serial signature');
    requireThat(!this.config.revoked.includes(digest(this.config.review)));
    authentic('review',decision,this.config.review);
    requireThat(decision.id===id && ['invalid','retry'].includes(decision.action));
    this.transaction(()=>{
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
    if(this.config.revoked.includes(digest(this.config.review)) || !row.problem || !floor || floor!==result.checkpoint) result.holds.push('custody');
    if(this.all('SELECT DISTINCT problem FROM legacy_holds').some(x=>reserved(new Set([row.problem]),x.problem))) result.holds.push('legacy_review');
    result.provisional=!!result.holds.length;
    return result;
  }
  approval(id,collaborators=[],authority=this.config) {
    const row=this.get('SELECT leaf,evidence FROM receipts JOIN jobs USING(id) WHERE id=?',id);
    const {receipt,catalog}=this.read(id);
    distinctKeys(authority.release,authority.review,this.config.root,catalog.signing);
    const evidence=JSON.parse(row.evidence);
    requireThat(evidence.result==='verified' && evidence.leaf===hash('leaf',receipt) && row.leaf===evidence.leaf &&
      typeof evidence.image==='string' && Array.isArray(authority.images) && authority.images.includes(evidence.image));
    requireThat(Array.isArray(collaborators) && collaborators.length<=50 && collaborators.every(accountId) &&
      new Set([receipt.account,...collaborators]).size===1+collaborators.length);
    return {id,authority:hash('authority',[authority.review,authority.release,authority.images]),leaf:row.leaf,verification:hash('check',evidence),account:receipt.account,collaborators};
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
    requireThat(encode(this.approval(auth.id,auth.collaborators,role))===encode(data));
  }
  publish(auth) {
    return this.transaction(()=>{
      this.guard();
      const prior=this.get('SELECT authorization FROM releases WHERE id=?',auth.id);
      this.approve(auth,!!prior);
      if(prior) {requireThat(prior.authorization===encode(auth));return false;}
      const active=this.catalog();
      const {receipt,catalog}=this.read(auth.id);
      distinctKeys(this.config.release,this.config.review,this.config.root,catalog.signing);
      requireThat(active.targets.some(t=>encode(t)===encode(receipt.target)));
      const now=Date.now();
      this.run('INSERT INTO releases VALUES(?,?,?)',auth.id,encode(auth),now);
      requireThat(this.run("UPDATE jobs SET state='published',changed=? WHERE id=? AND state='verified'",now,auth.id)===1);
      return true;
    });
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
