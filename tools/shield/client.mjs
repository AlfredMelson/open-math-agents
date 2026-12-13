// Contributor CLI. The only network requests are a read of our GitHub identity,
// a signed catalogue GET, and signed actions on one fixed, non-redirecting HTTPS route.
import { execFileSync } from 'node:child_process';
import * as fs from 'node:fs';
import { homedir } from 'node:os';
import { join, resolve, sep } from 'node:path';
import {
  BUNDLE, checkOpening, digest, encode, exact, hash, hex, POLICY, random, requestText, seal, validateFiles, verifyCatalog, verifyLog, verifyReceipt,
} from './protocol.mjs';

const url = 'https://lefttosolve.com/api/shield';
const decoder = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true });
const pathPattern = /^(proofs|statements|reductions|ShieldSupport)\/[A-Za-z0-9_][A-Za-z0-9_.'-]{0,199}\.lean$/;
const usage = 'See docs/shield/contributor.md for enable, submit, history, status, withdraw, verify, witness and audit.';
const states = new Map([
  ['queued', 'awaiting verification'], ['checking', 'verification in progress'],
  ['retry', 'verification interrupted, awaiting retry'], ['review', 'maintainer review required'],
  ['verified', 'certificate checked, independent source review required before publication or recognition'], ['invalid', 'verification unsuccessful'],
  ['withdrawn', 'withdrawn'], ['publishing', 'publication in progress'], ['published', 'published'],
]);

// Do not echo server errors, compiler output, filenames or account data into automation logs.
class Message extends Error {}
function requireThat(value, message = usage) { if (!value) throw new Message(message); }
function run(command, args, input) {
  return execFileSync(command, args, {
    input, encoding: 'utf8', stdio: ['pipe', 'pipe', 'ignore'], timeout: 60_000,
  }).trim();
}
function readJSON(file) {
  const stat = fs.lstatSync(file);
  requireThat(stat.isFile() && stat.size <= 16_000_000, 'Unsafe or oversized local record.');
  return JSON.parse(fs.readFileSync(file, 'utf8'));
}
function stateDir() {
  const dir = join(run('git', ['rev-parse', '--absolute-git-dir']), 'oma-shield');
  const st = fs.lstatSync(dir);
  requireThat(st.isDirectory() && st.uid === process.getuid() && !(st.mode & 0o077),
    'Shield needs a private Git state directory. Check its ownership and permissions.');
  return dir;
}
// Sync before linking. Simultaneous retries must use the SAME complete record.
// No partial job is eligible to POST, and a previous receipt is never overwritten.
function retain(dir, name, record) {
  const tmp = join(dir, '.tmp-' + random());
  const dest = join(dir, name);
  try {
    fs.writeFileSync(tmp, JSON.stringify(record), { flag: 'wx', mode: 0o600, flush: true });
    try { fs.linkSync(tmp, dest); } catch (e) { if (e.code !== 'EEXIST') throw e; }
    const fd = fs.openSync(dir, 'r');
    try { fs.fsyncSync(fd); } finally { fs.closeSync(fd); }
    return readJSON(dest);
  } finally { fs.rmSync(tmp, { force: true }); }
}
function source(path) {
  requireThat(pathPattern.test(path) && !path.includes('..'));
  const folder = path.split('/')[0];
  const unsafe = 'Use one regular, unlinked Lean file in the corresponding submission directory.';
  requireThat(fs.lstatSync(folder).isDirectory() && fs.realpathSync(path) === resolve(path), unsafe);
  const fd = fs.openSync(path, fs.constants.O_NOFOLLOW | fs.constants.O_NONBLOCK | fs.constants.O_RDONLY);
  try {
    const st = fs.fstatSync(fd);
    requireThat(st.isFile() && st.nlink === 1 && st.size > 0 && st.size <= 1_900_000, unsafe);
    const bytes = fs.readFileSync(fd);
    const content = decoder.decode(bytes);
    requireThat(bytes.length === st.size && content.trim() && Buffer.from(content).equals(bytes), unsafe);
    return [{ path, content }];
  } finally { fs.closeSync(fd); }
}
function jobName(account, files) {
  return digest(JSON.stringify([account, files])) + '.sealed.json';
}
function anchor() {
  const file = join(homedir(), '.config/lefttosolve/shield.json');
  try {
    const stat = fs.lstatSync(file);
    if (!stat.isFile() || stat.uid !== process.getuid() || (stat.mode & 0o022) ||
        fs.realpathSync(file).startsWith(process.cwd() + sep)) throw new Error();
    const trust = readJSON(file);
    const {root,minimumCatalogFrom=0,revoked=[]}=trust;
    if (typeof root !== 'string' || !root.startsWith('-----BEGIN PUBLIC KEY-----')) throw new Error();
    if(!Number.isSafeInteger(minimumCatalogFrom) || minimumCatalogFrom<0 ||
      !Array.isArray(revoked) || !revoked.every(hex)) throw new Error();
    return {root,minimumCatalogFrom,revoked,witness:trust.witness};
  } catch {
    throw new Message('Install the approved Shield trust file outside your checkout before continuing.');
  }
}
function trustedHistory(catalog,root) {
  const trust=anchor();
  requireThat(root===trust.root && [root,catalog.signing,catalog.encryption].every(k=>!trust.revoked.includes(digest(k))),
    'Revoked historical trust material. Preserve the receipt for independent review.');
}
async function currentCatalog(root,dir) {
  const c=verifyCatalog(await request(),root);
  const trust=anchor();
  requireThat(root===trust.root && c.from>=trust.minimumCatalogFrom &&
    [root,c.signing,c.encryption].every(k=>!trust.revoked.includes(digest(k))),
    'Retired trust material. Preserve existing receipts and contact maintainers.');
  // Persist the highest signed epoch observed by this checkout, including failed attempts.
  const name='catalog-'+c.from+'.epoch';
  const record=retain(dir,name,{id:hash('catalog-id',c)});
  requireThat(record.id===hash('catalog-id',c) && fs.readdirSync(dir).every(n=>{
    const m=/^catalog-(\d+)\.epoch$/.exec(n);
    return !m || Number(m[1])<=c.from;
  }), 'Catalogue rollback or conflicting signature. No protected upload attempted.');
  return c;
}
function identity() {
  try {
    const { id, login } = JSON.parse(run('gh', ['api', '--hostname', 'github.com', 'user']));
    if (!Number.isSafeInteger(id) || id < 1 || typeof login !== 'string' ||
        !/^[a-zA-Z0-9][a-zA-Z0-9-]{0,38}$/.test(login)) throw new Error();
    return { account: String(id), handle: login };
  } catch { throw new Message('Could not confirm your GitHub identity. Check gh auth status.'); }
}
async function post(who, action, data) {
  const body = { ...who, action, data, time: Date.now(), nonce: random() };
  const key = process.env.OMA_SSH_KEY || join(homedir(), '.ssh/id_ed25519');
  try {
    body.signature = run('ssh-keygen', ['-q', '-Y', 'sign', '-n', 'lefttosolve-shield', '-f', key],
      requestText(body)) + '\n';
  } catch { throw new Message('SSH signing failed. Check OMA_SSH_KEY and your agent.'); }
  return request('', body);
}
async function request(query = '', body) {
  const config = { redirect: 'error', signal: AbortSignal.timeout(120_000), cache: 'no-store' };
  if (body) {
    config.method = 'POST';
    config.headers = { 'content-type': 'application/json' };
    config.body = JSON.stringify(body);
  }
  const response = await fetch(url + query, config);
  if (!response.ok) {
    await response.body?.cancel();
    if (body?.action === 'status' && response.status === 404) return null;
    if (body?.action === 'submit' && response.status === 409) {
      throw new Message('Submission conflict. Check tools/oma.sh shield history and status for an earlier receipt.');
    }
    throw new Message('Shield could not confirm the request (HTTP ' + response.status +
      '). Check your credentials, clock and service availability.');
  }
  let size = 0;
  const chunks = [];
  for await (const chunk of response.body) {
    size += chunk.length;
    requireThat(size <= 16_000_000, 'Unexpected Shield response.');
    chunks.push(chunk);
  }
  const result = JSON.parse(decoder.decode(Buffer.concat(chunks)));
  requireThat(result && typeof result === 'object' && !Array.isArray(result), 'Unexpected Shield response.');
  return result;
}
// Fetch the public log to a fixed signed head even as new receipts arrive.
// The request contains only a sequence offset or a public catalogue digest.
async function audit(file, root, dir) {
  const saved = readJSON(file);
  const receipt = verifyReceipt(saved.receipt, saved.catalog, root);
  trustedHistory(saved.catalog,root);
  const prior = { seq: receipt.seq - 1, chain: receipt.prev };
  let page = await request('?after=' + prior.seq);
  const { checkpoint } = page;
  requireThat(hex(checkpoint.catalog) && hex(checkpoint.chain) && Number.isSafeInteger(checkpoint.seq) &&
    checkpoint.seq >= receipt.seq && Math.abs(Date.now() - checkpoint.at) <= 300_000);
  const catalog = receipt.catalog === checkpoint.catalog ? saved.catalog :
    await request('?catalog=' + checkpoint.catalog);
  trustedHistory(catalog,root);
  // Authenticate the advertised end before chasing any further pages.
  verifyLog([], checkpoint, catalog, root, checkpoint);
  requireThat(checkpoint.seq - prior.seq <= 100_000, 'Long log. Request an archival inclusion check from maintainers.');
  const entries = [];
  while (true) {
    const remaining = checkpoint.seq - prior.seq - entries.length;
    requireThat(Array.isArray(page.entries) && page.entries.length <= 500 &&
      page.entries.length >= Math.min(remaining, 500));
    entries.push(...page.entries.slice(0, remaining));
    if (prior.seq + entries.length === checkpoint.seq) break;
    page = await request('?after=' + (prior.seq + entries.length));
  }
  verifyLog(entries, checkpoint, catalog, root, prior, receipt);
  const name = checkpoint.seq + '.checkpoint.json';
  const earlier = retain(dir, name, { checkpoint, catalog });
  verifyLog(entries, earlier.checkpoint, earlier.catalog, root, prior, receipt);
  console.log('Receipt #' + receipt.seq + ' included through checkpoint #' + checkpoint.seq +
    '. Saved under the Git directory in oma-shield/' + name);
}
function confirm({ receipt, state, catalog }, account, root, dir, id, job, files) {
  const signed = catalog ?? job?.catalog;
  verifyReceipt(receipt, signed, root, job?.envelope);
  trustedHistory(signed,root);
  requireThat(receipt.id === id && hex(id) && receipt.account === account &&
    states.has(state), 'Unexpected receipt or status. Check your Shield history.');
  if (files) checkOpening(receipt, files, job.opening);
  const name = id + '.receipt.json';
  const saved = retain(dir, name, { receipt, catalog: signed });
  verifyReceipt(saved.receipt, saved.catalog, root, job?.envelope);
  requireThat(encode(saved.receipt) === encode(receipt),
    'Receipt conflict. Preserve the records and contact maintainers.');
  console.log('Shield receipt #' + receipt.seq + ' (' + new Date(receipt.received).toISOString() + ') ' +
    id + ' — ' + states.get(state) + '. Saved under the Git directory in oma-shield/' + name);
}

async function submit(path, who, root, dir, confidentialTarget, modules=[]) {
  const paths=[path,...modules.map(m=>'ShieldSupport/'+m+'.lean')];
  const files = paths.flatMap(source);
  const name = jobName(who.account, files);
  let job;
  if (fs.existsSync(join(dir, name))) {
    job = readJSON(join(dir, name));
    const { id } = job.envelope;
    checkOpening(job.envelope, files, job.opening);
    requireThat(hex(id) && job.envelope.account === who.account);
    // An acknowledgement may have been lost. Recover before checking live keys,
    // a new target or local Lean availability. Never re-encrypt an uncertain upload.
    requireThat(confidentialTarget === (job.envelope.target.problem === null),
      'Existing package uses a different target type. Check your Shield history.');
    const found = await post(who, 'status', { id });
    if (found) return confirm(found, who.account, root, dir, id, job, files);
    requireThat(!fs.existsSync(join(dir, id + '.receipt.json')),
      'An earlier receipt is missing from the service. Preserve your receipt and contact maintainers.');
  } else {
    const catalog = await currentCatalog(root,dir);
    const [kind, file] = path.split('/');
    const id = file.slice(0, -5);
    const problem = kind === 'reductions' ? id.replace(/\.R\d+$/, '') : id;
    const known = catalog.targets.find(t => t.problem === problem);
    requireThat(!confidentialTarget || !known, 'This target is public. Use --statement for an improvement.');
    const target = confidentialTarget ? catalog.targets.find(t => t.problem === null) : known;
    requireThat(target, 'Missing signed target. Check your checkout and pilot eligibility.');
    if(modules.length) requireThat(catalog.bundles===BUNDLE,
      'Private bundle custody is unavailable. Keep all files local.');
    validateFiles(target, files);
    try {
      run('git', ['merge-base', '--is-ancestor', target.base, 'HEAD']);
    } catch { throw new Message('The signed target base is missing. Update your trusted checkout.'); }
    if(!modules.length) try {
      execFileSync('tools/oma.sh', ['shield-local-check', path], { stdio: 'ignore' });
    } catch { throw new Message('Local check failed. Run the checker privately and correct the file.'); }
    requireThat(paths.every((p,i)=>source(p)[0].content===files[i].content), 'A file changed during checking. Retry.');
    const opening = random();
    const envelope = seal(catalog, who.account, target, files, opening);
    job = retain(dir, name, { catalog, envelope, opening });
  }
  // The key may have changed during a long check or after an interrupted POST.
  // Historical receipts remain recoverable, but never resend using a retired key.
  const live = await currentCatalog(root,dir);
  exact(job.envelope, 'version policy account target id catalog key commitment wrapped iv ciphertext tag');
  requireThat(hash('catalog-id', live) === job.envelope.catalog && encode(live) === encode(job.catalog),
    'Shield keys or targets changed. Keep the saved package and check your history before contacting maintainers.');
  checkOpening(job.envelope, files, job.opening);
  requireThat(job.envelope.account === who.account);
  const result = await post(who, 'submit', job.envelope);
  confirm(result, who.account, root, dir, job.envelope.id, job, files);
}

async function main(action, ...args) {
  if (!action || action === 'help') return console.log(usage);
  const {root,witness,revoked} = anchor();
  if(action==='witness') {
    requireThat((args.length===3 || args.length===4) && typeof witness==='string' && !revoked.includes(digest(witness)));
    const {receipt,catalog}=readJSON(args[0]);
    verifyReceipt(receipt,catalog,root);
    trustedHistory(catalog,root);
    const {inclusion}=await import('./witness.mjs');
    const prior=args.length===4 ? readJSON(args[3]).stamp : undefined;
    requireThat(args.length===3 || prior);
    inclusion(receipt,readJSON(args[2]),readJSON(args[1]).stamp,root,witness,prior);
    console.log('Receipt included at the independently witnessed head. This check establishes neither authorship nor priority entitlement.');
    return;
  }
  if (action === 'verify') {
    requireThat(args.length >= 1 && args.length<=17);
    const { receipt, catalog } = readJSON(args[0]);
    verifyReceipt(receipt, catalog, root);
    trustedHistory(catalog,root);
    if (args.length >= 2) {
      const files = [args[1],...args.slice(2).sort()].flatMap(source);
      const { opening, envelope } = readJSON(join(stateDir(), jobName(receipt.account, files)));
      verifyReceipt(receipt, catalog, root, envelope);
      checkOpening(receipt, files, opening);
    }
    console.log('Valid signed receipt #' + receipt.seq + (args.length >= 2 ? ', exact source matches.' : '.'));
    return;
  }
  requireThat(!process.env.OMA_SITE || process.env.OMA_SITE === 'https://lefttosolve.com',
    'Shield does not accept a custom site. No request sent.');
  const dir = stateDir();
  if (action === 'audit') {
    requireThat(args.length === 1);
    return audit(args[0], root, dir);
  }
  const who = identity();
  if (action === 'enable' || action === 'submit') {
    const name = POLICY + '-' + who.account + '.json';
    if (args.at(-1) === '--agree-apache-2.0') {
      args.pop();
      retain(dir, name, { agreed: true });
    }
    requireThat(fs.existsSync(join(dir, name)) && readJSON(join(dir, name)).agreed === true,
      'To authorize conditional Apache-2.0 publication for this account, read docs/shield/contributor.md ' +
      'and run tools/oma.sh shield enable --agree-apache-2.0.');
    if (action === 'enable') {
      requireThat(!args.length);
      console.log('Protected submissions enabled for this checkout. Legacy sends and public notes are disabled.');
      return;
    }
    if(args[0]==='--bundle') {
      const [,id,...modules]=args;
      requireThat(typeof id==='string' && /^[A-Za-z0-9_][A-Za-z0-9_.'-]{0,199}$/.test(id) &&
        !id.includes('..') && modules.length>=1 && modules.length<=15 &&
        modules.every(m=>/^[A-Z][A-Za-z0-9_]{0,62}$/.test(m)));
      console.error('Encrypted bundle custody only. Files receive structural checks and are held for review. No automatic Lean verification or publication.');
      return submit('proofs/'+id+'.lean',who,root,dir,false,modules.sort());
    }
    const confidentialTarget = args[0] === '--new-statement';
    const statement = confidentialTarget || args[0] === '--statement';
    if (statement) args.shift();
    requireThat(args.length && args.length <= 200 && args.every(x =>
      /^[A-Za-z0-9_][A-Za-z0-9_.'-]{0,199}$/.test(x) && !x.includes('..')));
    for (const id of args) {
      const kind = statement ? 'statements' : /\.R\d+$/.test(id) ? 'reductions' : 'proofs';
      await submit(kind + '/' + id + '.lean', who, root, dir, confidentialTarget);
    }
    return;
  }
  if (action === 'history') {
    const before = Number(args[0]);
    requireThat(!args.length || (args.length === 1 && Number.isSafeInteger(before) && before > 0));
    const { history, catalogs } = await post(who, action, args.length ? { before } : {});
    for (const row of history) confirm({ ...row, catalog: catalogs[row.receipt.catalog] },
      who.account, root, dir, row.receipt.id);
    if (!history.length) console.log('No receipts on this page.');
    return;
  }
  requireThat(['status', 'withdraw'].includes(action) && args.length === 1 && hex(args[0]));
  const [id] = args;
  const row = await post(who, action, { id });
  requireThat(row, 'No receipt found for this account. Check your Shield history.');
  confirm(row, who.account, root, dir, id);
}

main(...process.argv.slice(2)).catch(error => {
  console.error('oma: ' + (error instanceof Message ? error.message :
    'Shield could not verify the operation. Check your local files, trust file and Shield history.'));
  console.error('No public fallback. Keep your work and private state. Retry the same command after resolving the error.');
  process.exitCode = 1;
});
