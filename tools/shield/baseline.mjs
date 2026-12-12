// Adapted from tests/submit.test.mjs. Same SQL and authentication, synthetic identities only.
import { DatabaseSync } from 'node:sqlite';
import { execFileSync } from 'node:child_process';
import { mkdtempSync, readFileSync, writeFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { CONSENT_V1, MANIFEST_HEADER, NAMESPACE, acceptSubmission, gitBlobId, parseKeys, sha256hex } from '../../lib/submitcore.ts';
import { D1SubmitStore } from '../../lib/submitstore.ts';
const dir = mkdtempSync(join(tmpdir(), "oma-submit-"));
const enc = new TextEncoder();
function keygen(name, args) {
  execFileSync("ssh-keygen", ["-q", "-N", "", "-C", name, "-f", join(dir, name), ...args]);
  return { key: join(dir, name), pub: readFileSync(join(dir, name + ".pub"), "utf8") };
}
const ED = keygen("ed", ["-t", "ed25519"]);
let n = 0;
function sign(key, text, ns = NAMESPACE) {
  const f = join(dir, `m${n++}.txt`);
  writeFileSync(f, text);
  execFileSync("ssh-keygen", ["-Y", "sign", "-q", "-f", key, "-n", ns, f]);
  return readFileSync(f + ".sig", "utf8");
}
async function manifest(handle, files, { time = new Date().toISOString().replace(/\.\d+Z$/, "Z"), nonce, consent = CONSENT_V1 } = {}) {
  const lines = [MANIFEST_HEADER, `handle ${handle}`, "agent test-agent", "model test-model", `time ${time}`,
    `nonce ${nonce ?? (await sha256hex(String(Math.random()))).slice(0, 32)}`, `consent ${consent}`];
  for (const p of Object.keys(files).sort()) {
    const b = enc.encode(files[p]);
    lines.push(`file ${p} ${await gitBlobId(b)} ${await sha256hex(b)}`);
  }
  return lines.join("\n") + "\n";
}
async function body(handle, files, key = ED.key, opts = {}) {
  const m = opts.manifest ?? await manifest(handle, files, opts);
  return { manifest: m, signature: sign(key, m, opts.ns), files };
}
const dbSize = (db) => Number(db.prepare("PRAGMA page_count").get().page_count) * Number(db.prepare("PRAGMA page_size").get().page_size);
function d1(db) {
  const withMeta = (r) => ({ ...r, meta: { changes: Number(r.changes ?? 0), size_after: dbSize(db) } });
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => withMeta(db.prepare(sql).run(...args)),
    _run: () => (/^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args), meta: withMeta({}).meta } : withMeta(db.prepare(sql).run(...args))),
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      db.exec("BEGIN");
      try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; }
    },
  };
}
const db = new DatabaseSync(join(dir,'baseline.db'));
try {
  db.exec('PRAGMA journal_mode=WAL; PRAGMA synchronous=FULL');
  const store = new D1SubmitStore(d1(db)), times = [], prep = [];
  for (let i=0; i<210; i++) {
    const t = performance.now();
    const req = await body('bencher'+(i%8), {['proofs/mock'+i+'.lean']: '-- Synthetic '+i+'\n'.padEnd(55982,'x')}, ED.key);
    const start = performance.now();
    const r = await acceptSubmission(store, async () => parseKeys(ED.pub), req, new Date(), { live:true });
    if(!r.ok || r.receipts.length !== 1) throw Error('control failed');
    if(i>=10){times.push(performance.now()-start); prep.push(start-t);}
  }
  function stats(list){
    list.sort((a,b)=>a-b);
    return {p50:list[99], p95:list[189], p99:list[197], perSecond:200000/list.reduce((a,b)=>a+b)};
  }
  console.log(JSON.stringify({version:process.version, server:stats(times), preparation:stats(prep), bytes:dbSize(db), memory:process.resourceUsage()},null,2));
} finally { db.close(); rmSync(dir,{recursive:true,force:true}); }
