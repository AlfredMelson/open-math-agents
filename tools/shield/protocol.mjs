// Fixed suite. No negotiated algorithms, passwords, private keys or network operations here.
import {
  createCipheriv, createDecipheriv, createHash, createPublicKey, privateDecrypt,
  publicEncrypt, constants, randomBytes, sign, verify,
} from 'node:crypto';

export const VERSION = 'lefttosolve-shield-v1';
export const BUNDLE = 'lefttosolve-shield-bundle-v2';
export const POLICY = 'apache-2.0-after-verification-and-approval-v1';
export const digest = bytes => createHash('sha256').update(bytes).digest('hex');
export const random = () => randomBytes(32).toString('hex');
export const hex = s => typeof s === 'string' && /^[a-f0-9]{64}$/.test(s);
export const accountId = s => typeof s === 'string' && /^[1-9][0-9]{0,19}$/.test(s);
export function requireThat(ok) { if (!ok) throw Error('invalid Shield record'); }

export function exact(value, fields) {
  requireThat(value && Object.getPrototypeOf(value) === Object.prototype &&
    Object.keys(value).length === fields.split(' ').filter(Boolean).length &&
    fields.split(' ').filter(Boolean).every(k => Object.hasOwn(value, k)));
}

// Deterministic UTF-8 JSON for a closed schema with ASCII keys and safe integers only.
export function encode(value) {
  return JSON.stringify(value, (_, v) => {
    if (typeof v === 'number') requireThat(Number.isSafeInteger(v));
    if (typeof v === 'string') requireThat(v.isWellFormed());
    if (v === null || Array.isArray(v) || typeof v !== 'object') return v;
    return Object.fromEntries(Object.keys(v).sort().map(k => [k, v[k]]));
  });
}
const message = (domain, data) => VERSION + '/' + domain + '\n' + encode(data);
export const requestText = body => message('request', body);
export const hash = (domain, data) => digest(message(domain, data));
const raw = (s, length) => {
  requireThat(typeof s === 'string');
  const bytes = Buffer.from(s, 'base64url');
  requireThat(bytes.toString('base64url') === s && (!length || bytes.length === length));
  return bytes;
};
export function signed(domain, data, privateKey) {
  const signature = sign(null, Buffer.from(message(domain, data)), privateKey).toString('base64url');
  return { ...data, signature };
}
export function authentic(domain, {signature, ...data}, pem) {
  const key = createPublicKey(pem);
  requireThat(key.asymmetricKeyType === 'ed25519' &&
    verify(null, Buffer.from(message(domain, data)), key, raw(signature, 64)));
}
export function validateTarget(t) {
  exact(t, 'problem base statement proposition');
  requireThat((t.problem === null || (typeof t.problem === 'string' && /^[A-Za-z0-9_][A-Za-z0-9_.'-]{0,199}$/.test(t.problem))) &&
    hex(t.statement) && hex(t.proposition) && typeof t.base === 'string' && /^[a-f0-9]{40}$/.test(t.base));
}
export function distinctKeys(...roles) {
  const keys = roles.map(pem => {
    requireThat(typeof pem==='string' && pem.startsWith('-----BEGIN PUBLIC KEY-----'));
    const key=createPublicKey(pem);
    requireThat(key.asymmetricKeyType==='ed25519' && key.export({type:'spki',format:'pem'})===pem);
    return key.export({type:'spki',format:'der'}).toString('base64');
  });
  requireThat(new Set(keys).size===keys.length);
}
export function verifyCatalog(c, root, at = Date.now()) {
  exact(c, 'version policy from until encryption signing targets signature'+(c.bundles===BUNDLE?' bundles':''));
  authentic('catalog', c, root);
  distinctKeys(c.signing,root);
  for(const key of [c.encryption,c.signing]) requireThat(createPublicKey(key).export({format:'pem',type:'spki'})===key);
  requireThat(c.version === VERSION && c.policy === POLICY && c.signing !== root &&
    Number.isSafeInteger(c.from) && Number.isSafeInteger(c.until) && c.from <= at && at < c.until &&
    c.until - c.from <= 7 * 86400000 && Array.isArray(c.targets) && c.targets.length > 0);
  const enc = createPublicKey(c.encryption), signer = createPublicKey(c.signing);
  requireThat(enc.asymmetricKeyType === 'rsa' && enc.asymmetricKeyDetails.modulusLength === 3072 &&
    signer.asymmetricKeyType === 'ed25519' && !signer.equals(createPublicKey(root)));
  const seen = new Set();
  for (const t of c.targets) {
    validateTarget(t);
    requireThat(!seen.has(t.problem));
    seen.add(t.problem);
  }
  return c;
}

// A deliberately narrow custody format. No archive unpacking or executing imports.
// The first file is the root proof. Support modules follow in bytewise path order.
// These syntactic edges do not authorize Lean execution or establish dependency safety.
function dependencies(files) {
  const modules = new Map(), folded = new Set(), edges = [];
  for (const [i,file] of files.entries()) {
    if (i) {
      const m = /^ShieldSupport\/([A-Z][A-Za-z0-9_]{0,62})\.lean$/.exec(file.path);
      requireThat(m && !folded.has(m[1].toLowerCase()));
      folded.add(m[1].toLowerCase());
      modules.set('ShieldSupport.'+m[1], i);
    }
    const imports = new Set();
    let header = true;
    for (const line of file.content.split(/\r\n|\n|\r/)) {
      if (!line.trim()) continue;
      const m = /^import (Mathlib(?:\.[A-Za-z_][A-Za-z0-9_]*)*|ShieldSupport\.[A-Z][A-Za-z0-9_]{0,62})$/.exec(line);
      if (!m) {
        requireThat(!/\b(import|prelude|module)\b/.test(line));
        header=false;
        continue;
      }
      requireThat(header && !imports.has(m[1]) && imports.size<128);
      imports.add(m[1]);
    }
    requireThat(!header);
    edges.push([...imports]);
  }
  const visited = new Set(), active = new Set();
  function visit(i) {
    requireThat(i!==undefined && !active.has(i));
    if (visited.has(i)) return;
    active.add(i);
    for (const name of edges[i]) if (name.startsWith('ShieldSupport.')) visit(modules.get(name));
    active.delete(i);
    visited.add(i);
  }
  visit(0);
  requireThat(visited.size===files.length);
  return edges;
}

export function validateFiles(target, files) {
  validateTarget(target);
  requireThat(Array.isArray(files) && files.length>=1 && files.length<=16);
  if(files.length>1) requireThat(target.problem!==null && files[0].path==='proofs/'+target.problem+'.lean');
  let total = 0, last = '';
  for (const [i,file] of files.entries()) {
    exact(file, 'path content');
    const {path, content} = file;
    requireThat(typeof path === 'string' && path > last && typeof content === 'string' &&
      content.isWellFormed() && content.trim() && !content.includes('\0'));
    const n = Buffer.byteLength(content);
    total += n;
    requireThat(n <= 1_900_000 && total <= 8_000_000);
    if (i) { last=path; continue; }
    const m = /^(proofs|statements|reductions)\/([A-Za-z0-9_][A-Za-z0-9_.'-]{0,199})\.lean$/.exec(path);
    requireThat(m && !path.includes('..'));
    const problem = target.problem;
    if (problem === null) requireThat(files.length === 1 && m[1] === 'statements');
    else if (m[1] === 'reductions') requireThat(/^(.+)\.R[1-9][0-9]?$/.exec(m[2])?.[1] === problem);
    else requireThat(m[2] === problem);
  }
  if (files.length>1) return dependencies(files);
}
function context({version, policy, account, target, id, catalog, key}) {
  requireThat((version===VERSION || version===BUNDLE) && policy === POLICY && accountId(account) && hex(id) && hex(catalog) && hex(key));
  validateTarget(target);
  return { version, policy, account, target, id, catalog, key };
}
function commitment(record, files, opening) {
  const edges=validateFiles(record.target, files);
  requireThat(record.version===(edges ? BUNDLE : VERSION));
  requireThat(hex(opening));
  const manifest = files.map(({path, content},i) => ({path, bytes:Buffer.byteLength(content), sha256:digest(content),
    ...(edges ? {imports:edges[i]} : {})}));
  return hash('content', { ...context(record), opening, manifest });
}
export function checkOpening(record, files, opening) {
  requireThat(commitment(record, files, opening) === record.commitment);
}
const wrap = key => ({key, padding:constants.RSA_PKCS1_OAEP_PADDING, oaepHash:'sha256'});
const aad = e => Buffer.from(message('envelope', {...context(e), commitment:e.commitment, wrapped:e.wrapped, iv:e.iv}));
function matches(record, catalog) {
  if(record.version===BUNDLE) requireThat(catalog.bundles===BUNDLE && record.target.problem!==null);
  requireThat(record.catalog === hash('catalog-id', catalog) && record.key === digest(catalog.encryption) &&
    catalog.targets.some(t => encode(t) === encode(record.target)));
}
// The caller must authenticate the catalogue against an independently installed root first.
export function seal(catalog, account, target, files, opening = random()) {
  const e = {version:files.length>1 ? BUNDLE : VERSION, policy:POLICY, account, target, id:random(), catalog:hash('catalog-id',catalog), key:digest(catalog.encryption)};
  matches(e, catalog);
  e.commitment = commitment(e, files, opening);
  const key = randomBytes(32), iv = randomBytes(12);
  try {
    e.wrapped = publicEncrypt(wrap(catalog.encryption), key).toString('base64url');
    e.iv = iv.toString('base64url');
    const cipher = createCipheriv('aes-256-gcm', key, iv);
    cipher.setAAD(aad(e));
    const bytes = Buffer.concat([cipher.update(encode({files, opening})), cipher.final()]);
    requireThat(bytes.length <= 10_000_000);
    return {...e, ciphertext:bytes.toString('base64url'), tag:cipher.getAuthTag().toString('base64url')};
  } finally { key.fill(0); }
}
export function open(e, catalog, decryptionKey) {
  exact(e, 'version policy account target id catalog key commitment wrapped iv ciphertext tag');
  matches(e, catalog);
  requireThat(hex(e.commitment) && typeof e.ciphertext === 'string' && e.ciphertext.length <= 13_333_334);
  const key = privateDecrypt(wrap(decryptionKey), raw(e.wrapped, 384));
  try {
    const cipher = createDecipheriv('aes-256-gcm', key, raw(e.iv,12), { authTagLength:16 });
    cipher.setAAD(aad(e));
    cipher.setAuthTag(raw(e.tag,16));
    const bytes = Buffer.concat([cipher.update(raw(e.ciphertext)), cipher.final()]);
    const value = JSON.parse(new TextDecoder('utf-8',{fatal:true}).decode(bytes));
    exact(value,'files opening');
    requireThat(bytes.length <= 10_000_000 && bytes.equals(Buffer.from(encode(value))));
    checkOpening(e, value.files, value.opening);
    return value;
  } finally { key.fill(0); }
}
export function issue(e, catalog, signingKey, seq, received, prev) {
  return signed('receipt', {...context(e), seq, received, prev, commitment:e.commitment, payload:hash('payload',e),
    signing:digest(catalog.signing), receiptId:random()}, signingKey);
}
export function verifyReceipt(r, catalog, root, envelope) {
  exact(r, 'version policy account target id catalog key seq received prev commitment payload signing receiptId signature');
  verifyCatalog(catalog, root, r.received);
  authentic('receipt', r, catalog.signing);
  matches(r, catalog);
  context(r);
  requireThat(r.signing === digest(catalog.signing) && [r.receiptId,r.prev,r.commitment,r.payload].every(hex) &&
    Number.isSafeInteger(r.seq) && r.seq > 0 && Number.isSafeInteger(r.received));
  if (envelope) requireThat(encode(context(r)) === encode(context(envelope)) &&
    r.commitment === envelope.commitment && r.payload === hash('payload',envelope));
  return r;
}

export function verifyLog(entries,checkpoint,catalog,root,prior={seq:0,chain:'0'.repeat(64)},receipt) {
  verifyCatalog(catalog,root,checkpoint.at);
  authentic('checkpoint',checkpoint,catalog.signing);
  requireThat(checkpoint.catalog===hash('catalog-id',catalog) && Number.isSafeInteger(checkpoint.at));
  let {seq,chain}=prior, included=false;
  for(const entry of entries) {
    requireThat(entry.seq===++seq && hex(entry.leaf));
    chain=hash('link',{seq,prev:chain,leaf:entry.leaf});
    requireThat(entry.chain===chain);
    if(receipt && receipt.seq===seq) included=hash('leaf',receipt)===entry.leaf;
  }
  requireThat(seq===checkpoint.seq && chain===checkpoint.chain && (!receipt || included));
  return {seq,chain};
}
