// Local, synthetic data only. See docs/shield/budget.md for the pre-set thresholds.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {mkdtempSync, readFileSync, rmSync} from 'node:fs';
import {availableParallelism, tmpdir} from 'node:os';
import {join} from 'node:path';
import {isMainThread, parentPort, workerData, Worker} from 'node:worker_threads';
import {fixture, pair} from '../../tests/shield-fixture.mjs';
import {parseKeys} from '../../lib/submitcore.ts';
import {Store} from './store.mjs';
import {health} from './operations.mjs';
import {handle} from './service.mjs';
import {digest, encode, hash, open, random, requestText, seal, signed, verifyCatalog, verifyLog, verifyReceipt} from './protocol.mjs';

const writers = 4, count = 500, size = 56_000, now = () => performance.now();
function stats(samples) {
  const values = [...samples].sort((a,b) => a-b);
  const p = n => values[Math.ceil(values.length * n / 100)-1];
  return {n:values.length,p50:p(50),p95:p(95),p99:p(99),max:values.at(-1),
    perSecond:values.length*1000/values.reduce((a,b) => a+b,0)};
}
const summarize = rows => Object.fromEntries(Object.keys(rows[0]).map(k => [k,stats(rows.map(r => r[k]))]));
function phase() {
  const cpu = process.cpuUsage(), start = now();
  return (n) => {
    const ms = now()-start, {user,system} = process.cpuUsage(cpu);
    return {ms,perSecond:n*1000/ms,cpuMs:(user+system)/1000,peakProcessKiB:process.resourceUsage().maxRSS};
  };
}
function allocation(store) {
  return store.get('PRAGMA page_size').page_size * store.get('PRAGMA page_count').page_count;
}

// Measure the existing handler and transaction without reimplementing either.
class TimedStore extends Store {
  admit(...args) {
    const start = now();
    try { return super.admit(...args); }
    finally { this.admission = now()-start; }
  }
  transaction(fn) {
    const start = now();
    return super.transaction(() => {
      this.begin = now()-start;
      return fn();
    });
  }
}
function submitter(store,key,pub) {
  return async (data, expected = 200) => {
    const start = now();
    const {account} = data;
    const body = {account,handle:'bench'+account,time:Date.now(),nonce:random(),action:'submit',data};
    body.signature = execFileSync('ssh-keygen',['-q','-Y','sign','-n','lefttosolve-shield','-f',key],
      {input:requestText(body),encoding:'utf8'});
    const request = new Request('https://bench.invalid/api/shield',{method:'POST',body:JSON.stringify(body)});
    const cpu = isMainThread && process.cpuUsage(), ready = now();
    const response = await handle(request,store,async () => parseKeys(pub));
    const end = now(), used = cpu && process.cpuUsage(cpu);
    const result = await response.json();
    assert.equal(response.status,expected,result.error);
    if(expected !== 200) return;
    const receipt = verifyReceipt(result.receipt,result.catalog,store.config.root,data);
    return {receipt,serverCpuMs:used && (used.user+used.system)/1000,
      timing:{signAndPack:ready-start,server:end-ready,admit:store.admission,
      handlerOutsideAdmit:end-ready-store.admission}};
  };
}
const files = (label,bytes) => [{path:'proofs/mo-1.lean',content:('-- Synthetic '+label).padEnd(bytes,'x')}];

async function serial(path,{config,target},ssh,bytes,n) {
  const s = new TimedStore(path,config,true), post = submitter(s,ssh.key,ssh.pub);
  try {
    const rows = [];
    let finish, serverCpuMs = 0, wire;
    verifyCatalog(config.catalog,config.root);
    for(let i=-10;i<n;i++) {
      if(i===0) finish = phase();
      const f = files(i,bytes), account = String(1+(i+10)%8);
      const start = now(), e = seal(config.catalog,account,target,f), sealed = now();
      const opened = open(e,config.catalog,config.decrypt[e.key]), end = now();
      assert.equal(opened.files[0].content,f[0].content);
      const {timing,serverCpuMs:cpu} = await post(e);
      if(i>=0) {
        serverCpuMs += cpu;
        rows.push({...timing,seal:sealed-start,open:end-sealed,combined:end-start,
          prepare:sealed-start+timing.signAndPack});
        wire = Buffer.byteLength(encode(e));
      }
    }
    return {bytes,wire,dbBytes:allocation(s),serverCpuMs,...finish(n),...summarize(rows)};
  } finally { s.db.close(); }
}

function rotated({config,authority}) {
  const signing = pair(), encryption = pair('rsa');
  const {signature,...old} = config.catalog;
  const catalog = signed('catalog',{...old,signing:signing.public,encryption:encryption.public},authority.private);
  return {...config,catalog,signing:signing.private,decrypt:{...config.decrypt,[digest(encryption.public)]:encryption.private}};
}

async function burst(s,{id,ssh,next,target}) {
  const post = submitter(s,ssh.key,ssh.pub);
  const rows = [], retries = [], acks = [];
  let previous;
  for(let i=0;i<count;i++) {
    if(i===count/2) {
      s.config = next;
      verifyCatalog(next.catalog,next.root);
      const retry = await post(previous.data);
      assert.deepEqual(retry.receipt,previous.receipt);
      retries.push(retry.timing.server);
    }
    const account = String(1+16*id+i%16);
    const data = seal(s.config.catalog,account,target,files(id+'-'+i,size));
    if(i===100) {
      // Only this connection aborts. Other writers can keep committing.
      s.db.exec("CREATE TEMP TRIGGER interrupt BEFORE INSERT ON jobs BEGIN SELECT RAISE(ABORT,'interruption'); END");
      await post(data,503);
      assert.equal(s.get('SELECT id FROM receipts WHERE id=?',data.id),undefined);
      s.db.exec('DROP TRIGGER temp.interrupt');
    }
    const {receipt,timing} = await post(data);
    rows.push({server:timing.server,admit:timing.admit,begin:s.begin});
    acks.push({seq:receipt.seq,id:data.id,leaf:hash('leaf',receipt)});
    previous = {data,receipt};
    if(i%10===0) {
      const retry = await post(data);
      assert.deepEqual(retry.receipt,receipt);
      retries.push(retry.timing.server);
    }
  }
  return {rows,retries,acks};
}

async function drain(s) {
  const rows = [], policy = {image:s.config.images[0]};
  for(;;) {
    const start = now();
    const done = await s.work(job => job.files[0].content.startsWith('-- Synthetic ') ? 'verified' : 'invalid',policy);
    if(!done) return rows;
    rows.push(now()-start);
  }
}
async function group(job,args) {
  const finish = phase();
  const results = await Promise.all(Array.from({length:writers},(_,id) => new Promise((resolve,reject) => {
    const worker = new Worker(new URL(import.meta.url),{workerData:{job,id,...args}});
    let result;
    worker.once('message',message => {result = message;});
    worker.once('error',reject);
    worker.once('exit',code => code===0 && result ? resolve(result) : reject(Error(job+' worker failed')));
  })));
  return {results,wall:finish(count*writers)};
}

function publish(s,f,ids) {
  const rows = [], finish = phase();
  for(const id of ids) {
    const start = now();
    const data = s.approval(id);
    const comparison = signed('comparison',{id,leaf:data.leaf,verification:data.verification,proof:random()},f.review.private);
    const auth = signed('release',{...data,comparison},f.release.private);
    const ready = now();
    assert.equal(s.publish(auth),true);
    const end = now();
    assert.equal(s.publish(auth),false);
    const replay = now();
    assert.equal(s.publication(id).receipt.id,id);
    rows.push({authorize:ready-start,publish:end-ready,replay:replay-end,read:now()-replay});
  }
  return {...finish(ids.length),...summarize(rows)};
}

async function run(dir) {
  const key = join(dir,'ssh');
  execFileSync('ssh-keygen',['-t','ed25519','-N','','-C','synthetic','-q','-f',key]);
  const ssh = {key,pub:readFileSync(key+'.pub','utf8')};
  const f = fixture(), {config,target} = f, next = rotated(f);
  const data = {node:process.version,platform:process.platform,arch:process.arch,cores:availableParallelism(),writers};
  data.ordinary = await serial(join(dir,'ordinary.db'),f,ssh,size,200);
  data.large = await serial(join(dir,'large.db'),f,ssh,1_900_000,50);
  const path = join(dir,'burst.db'), n = writers*count;
  new Store(path,config,true).db.close();
  const burst = await group('burst',{path,config,next,target,ssh});
  const acks = burst.results.flatMap(x => x.acks).sort((a,b) => a.seq-b.seq);
  assert.equal(acks.length,n);
  const store = new Store(path,next);
  try {
    data.burst = {...burst.wall,...summarize(burst.results.flatMap(x => x.rows)),
      retry:stats(burst.results.flatMap(x => x.retries)),aborted:writers,
      bytes:allocation(store),envelopes:store.get('SELECT SUM(bytes) AS total FROM receipts').total};
    const log = store.all('SELECT seq,id,leaf FROM receipts ORDER BY seq');
    for(let i=0;i<n;i++) {
      assert.equal(acks[i].seq,i+1);
      assert.deepEqual({...log[i]},acks[i]);
    }
    assert.equal(log.length,n);
    assert.equal(store.get('SELECT count(*) AS n FROM requests').n,n);
    const entries = [];
    let page;
    do {
      page = store.log(entries.length);
      entries.push(...page.entries);
    } while(entries.length<n && page.entries.length);
    assert.equal(verifyLog(entries,page.checkpoint,next.catalog,next.root).seq,n);
    assert.equal(store.activity(target.problem).pending,n);
    next.floor = store.recovery();
    data.oldestQueueMs = Date.now()-store.get('SELECT MIN(received) AS at FROM receipts').at;
    const recovery = await group('drain',{path,config:next});
    data.drain = {...recovery.wall,work:stats(recovery.results.flat()),perWorker:recovery.results.map(r => r.length)};
    data.drain.queuedMs = stats(store.all("SELECT at-received AS ms FROM events JOIN receipts USING(id) WHERE state='checking'").map(r => r.ms));
    assert.equal(store.activity(target.problem).verified,n);
    assert.equal(data.drain.work.n,n);
    data.release = publish(store,f,acks.filter((_,i) => i%10===0).map(x => x.id));
    data.dbBytes = allocation(store);
    next.floor = store.recovery();
  } finally { store.db.close(); }
  const start = now();
  const s = new Store(path,next);
  data.reopenMs = now()-start;
  try {
    const finish = phase();
    data.audit = {...health(s,true),...finish(n)};
    for(const key of ['errors','missing','releaseMismatch','lapsed','review','retry']) assert.equal(data.audit[key],0);
    assert.equal(data.audit.accepted,n);
    assert.equal(data.audit.published,data.release.publish.n);
    assert.equal(data.audit.ready,true);
  } finally { s.db.close(); }
  return data;
}

if(isMainThread) {
  const dir = mkdtempSync(join(tmpdir(),'shield-bench-'));
  try { console.log(JSON.stringify(await run(dir),null,2)); }
  finally { rmSync(dir,{recursive:true,force:true}); }
} else {
  const s = new TimedStore(workerData.path,workerData.config);
  try { parentPort.postMessage(await (workerData.job==='burst' ? burst(s,workerData) : drain(s))); }
  finally { s.db.close(); }
}
