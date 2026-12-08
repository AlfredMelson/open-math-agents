import { createHash, sign, verify } from 'node:crypto';
export const sha256 = value => createHash('sha256').update(value).digest('hex');
export const digest = value => typeof value === 'string' && /^[a-f0-9]{64}$/.test(value);
export const positive = n => Number.isSafeInteger(n) && n > 0;
export const nonnegative = n => Number.isSafeInteger(n) && n >= 0;
export const identifier = s => typeof s === 'string' && /^[a-z0-9][a-z0-9_.:-]{0,159}$/.test(s);
export const github = s => typeof s === 'string' && /^github:[1-9][0-9]{0,19}$/.test(s);
export const object = x => x !== null && typeof x === 'object' && Object.getPrototypeOf(x) === Object.prototype;
export const shape = (x, fields) => object(x) && Object.keys(x).length === fields.length && fields.every(k=>Object.hasOwn(x,k));
export const sortedUnique = (a, predicate=digest, max=256) => Array.isArray(a) && a.length<=max && a.every((v,i)=>predicate(v)&&(!i||a[i-1]<v));
export const same = (a,b) => Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>x===b[i]);
export const sorted = a => [...new Set(a)].sort();
export const subset = (a,b) => a.every(x=>b.includes(x));
export function canonical(value, limit=65536) {
  const out=[]; let bytes=0;
  function put(s){bytes+=Buffer.byteLength(s);if(bytes>limit)throw new RangeError('wire-size');out.push(s);}
  function walk(x,depth){
    if(depth>20)throw new RangeError('wire-depth');
    if(x===null||typeof x==='boolean'||Number.isSafeInteger(x)){put(JSON.stringify(x));return;}
    if(typeof x==='string'){if(x.length>limit-bytes)throw new RangeError('wire-size');put(JSON.stringify(x));return;}
    if(Array.isArray(x)){if(x.length>limit-bytes)throw new RangeError('wire-size');put('[');for(let i=0;i<x.length;i++){if(i)put(',');walk(x[i],depth+1);}put(']');return;}
    if(!object(x))throw new TypeError('non-JSON wire');
    const keys=Object.keys(x).sort();if(keys.length>limit-bytes)throw new RangeError('wire-size');put('{');
    for(let i=0;i<keys.length;i++){const k=keys[i];if(i)put(',');walk(k,depth+1);put(':');walk(x[k],depth+1);}put('}');
  }
  walk(value,0);return out.join('');
}
export const hash = (x,limit) => sha256(canonical(x,limit));
// Separate namespace: old fixture signatures cannot be replayed as expansion receipts.
const factBytes = (issuer,kind,body) => Buffer.from(canonical(['lts.expansion.fact.v1',issuer,kind,body]));
export const factDigest = x => sha256(factBytes(x.issuer,x.kind,x.body));
export function signFact(issuer,kind,body,key){return {issuer,kind,body,signature:sign(null,factBytes(issuer,kind,body),key).toString('base64')};}
export function trusted(receipt, kind, trust, at){
  try{
    if(!shape(receipt,['issuer','kind','body','signature'])||receipt.kind!==kind||!identifier(receipt.issuer)||
       typeof receipt.signature!=='string'||!/^[A-Za-z0-9+/]{86}==$/.test(receipt.signature))return false;
    const grant=trust.get(receipt.issuer);
    if(!grant||grant.kind!==kind||grant.publicKey?.type!=='public'||grant.publicKey.asymmetricKeyType!=='ed25519'||
      !positive(at)||!positive(grant.validFrom)||!positive(grant.validThrough)||at<grant.validFrom||at>grant.validThrough||
      !(grant.revokedAt===null||(positive(grant.revokedAt)&&at<grant.revokedAt)))return false;
    const sig=Buffer.from(receipt.signature,'base64');
    return sig.toString('base64')===receipt.signature&&verify(null,factBytes(receipt.issuer,kind,receipt.body),grant.publicKey,sig);
  }catch{return false;}
}
export function independent(receipts,trust){
  try{const keys=receipts.map(r=>trust.get(r.issuer).publicKey);return keys.every((k,i)=>keys.slice(0,i).every(p=>!k.equals(p)));}catch{return false;}
}
