// Trusted, offline custody utilities. Paths are inside an owner-only directory.
// The service signing key, root, witness and publication keys never enter a backup.
import {backup} from 'node:sqlite';
import {createPrivateKey, createPublicKey, createCipheriv, createDecipheriv, randomBytes,
  createHash, publicEncrypt, privateDecrypt, constants} from 'node:crypto';
import {createReadStream,createWriteStream,writeFileSync,readFileSync,openSync,closeSync,fsyncSync,
  lstatSync,rmSync,renameSync,existsSync,mkdtempSync} from 'node:fs';
import {pipeline} from 'node:stream/promises';
import {Readable} from 'node:stream';
import {join,dirname,isAbsolute,resolve} from 'node:path';
import {requireThat,hash,digest,authentic,signed,encode,exact,verifyCatalog,distinctKeys,hex} from './protocol.mjs';
import {checkStore,checkStamp,policyId} from './witness.mjs';
import {Store} from './store.mjs';
import {health} from './operations.mjs';

const publicOf=key=>createPublicKey(createPrivateKey(key)).export({type:'spki',format:'pem'});
const rsa=key=>({key,padding:constants.RSA_PKCS1_OAEP_PADDING,oaepHash:'sha256'});
const aad=(context,label,wrapped,iv)=>Buffer.from(encode({context,label,wrapped,iv}));
const sync=p=>{const fd=openSync(p,'r');try{fsyncSync(fd);}finally{closeSync(fd);}};
export function privatePath(p,file=false) {
  requireThat(isAbsolute(p) && resolve(p)===p);
  const st=lstatSync(p);
  requireThat((file ? st.isFile() && st.nlink===1 : st.isDirectory()) &&
    st.uid===process.getuid() && !(st.mode&0o077));
}
function destinations(path) {
  privatePath(dirname(path));
  requireThat(!existsSync(path));
  const tmp=mkdtempSync(join(dirname(path),'.shield-'));
  return {
    tmp,
    commit(){sync(tmp);requireThat(!existsSync(path));renameSync(tmp,path);sync(dirname(path));},
    discard(){rmSync(tmp,{force:true,recursive:true});}
  };
}
function validateCustodians(c,keys) {
  exact(keys,'data escrow');
  requireThat(keys.data!==keys.escrow);
  for(const key of Object.values(keys)) {
    const k=createPublicKey(key);
    requireThat(k.asymmetricKeyType==='rsa' && k.asymmetricKeyDetails.modulusLength===3072 &&
      k.export({type:'spki',format:'pem'})===key && key!==c.catalog.encryption &&
      !Object.hasOwn(c.decrypt,digest(key)));
  }
}
function checkKeys(c) {
  verifyCatalog(c.catalog,c.root);
  distinctKeys(c.root,c.catalog.signing,c.review,c.release);
  requireThat(hex(c.indexKey) && c.decrypt && Array.isArray(c.revoked) && c.revoked.every(hex));
  requireThat(publicOf(c.signing)===c.catalog.signing &&
    publicOf(c.decrypt[digest(c.catalog.encryption)])===c.catalog.encryption);
  for(const [id,k] of Object.entries(c.decrypt)) requireThat(digest(publicOf(k))===id);
  for(const key of [c.root,c.catalog.signing,c.catalog.encryption,c.release,c.review])
    requireThat(!c.revoked.includes(digest(key)));
}
// Only routine rotations. Compromise, a changed identity/index and lost authority require suspension.
export function checkRotation(s,next,stamp,witness) {
  const prior=s.config;
  checkStore(s,stamp,witness,true);
  requireThat(policyId(prior)===stamp.policy && prior.root===next.root && prior.indexKey===next.indexKey &&
    prior.database===next.database && prior.review===next.review && prior.release===next.release &&
    prior.revoked.every(x=>next.revoked.includes(x)) &&
    next.catalog.from>prior.catalog.from && next.catalog.until>=prior.catalog.until);
  checkKeys(next);
  distinctKeys(next.root,witness,next.catalog.signing,next.review,next.release);
  requireThat(!next.revoked.includes(digest(witness)));
  const authorities=new Set();
  for(const role of [next,...next.archives??[]]) {
    distinctKeys(witness,next.root,next.catalog.signing,role.review,role.release);
    requireThat(![role.review,role.release].some(key=>next.revoked.includes(digest(key))));
    authorities.add(hash('authority',[role.review,role.release,role.images]));
  }
  for(const row of s.db.prepare('SELECT authorization FROM releases').iterate())
    requireThat(authorities.has(JSON.parse(row.authorization).authority));
  for(const row of s.db.prepare("SELECT evidence FROM jobs WHERE state='verified'").iterate())
    requireThat(next.images.includes(JSON.parse(row.evidence).image));
  for(const {catalog} of s.all('SELECT DISTINCT catalog FROM receipts JOIN objects USING(id)')) {
    const c=s.catalogAt(catalog);
    requireThat(publicOf(next.decrypt[digest(c.encryption)])===c.encryption &&
      !next.revoked.includes(digest(c.encryption)) && !next.revoked.includes(digest(c.signing)));
  }
  return hash('rotation',{previous:stamp.policy,next:policyId(next),floor:stamp.floor});
}
async function fileDigest(path) {
  const h=createHash('sha256');
  for await (const chunk of createReadStream(path)) h.update(chunk);
  return h.digest('hex');
}
async function sealPart(dir,label,source,key,context) {
  const secret=randomBytes(32);
  try {
    const iv=randomBytes(12).toString('base64url');
    const wrapped=publicEncrypt(rsa(key),secret).toString('base64url');
    const cipher=createCipheriv('aes-256-gcm',secret,Buffer.from(iv,'base64url'));
    cipher.setAAD(aad(context,label,wrapped,iv));
    const dst=join(dir,label);
    await pipeline(source,cipher,createWriteStream(dst,{flags:'wx',mode:0o600,flush:true}));
    return {iv,wrapped,tag:cipher.getAuthTag().toString('base64url'),digest:await fileDigest(dst)};
  } finally {secret.fill(0);}
}
async function unseal(dir,label,info,priv,context,output) {
  exact(info,'iv wrapped tag digest');
  const path=join(dir,label);
  privatePath(path,true);
  requireThat(await fileDigest(path)===info.digest);
  const secret=privateDecrypt(rsa(priv),Buffer.from(info.wrapped,'base64url'));
  try {
    const decipher=createDecipheriv('aes-256-gcm',secret,Buffer.from(info.iv,'base64url'),{authTagLength:16});
    decipher.setAAD(aad(context,label,info.wrapped,info.iv));
    decipher.setAuthTag(Buffer.from(info.tag,'base64url'));
    if(output) {
      // A partial stream stays in private scratch and is never opened before authentication.
      await pipeline(createReadStream(path),decipher,createWriteStream(output,{flags:'wx',mode:0o600,flush:true}));
    } else {
      requireThat(lstatSync(path).size<=16_000_000);
      const bytes=Buffer.concat([decipher.update(readFileSync(path)),decipher.final()]);
      try {return JSON.parse(bytes.toString());} finally {bytes.fill(0);}
    }
  } finally {secret.fill(0);}
}
function checkCopy(path,config,stamp,witness) {
  const db=new Store(path,{...config,floor:stamp.floor});
  try {
    checkStore(db,stamp,witness,true);
    const audit=health(db,true);
    requireThat(!audit.errors && !audit.missing && !audit.releaseMismatch && audit.accepted===stamp.floor.seq);
    db.db.exec('PRAGMA wal_checkpoint(TRUNCATE)');
  } finally {db.db.close();}
}
function binding(c,keys,stamp) {
  return hash('recovery-v2',{stamp,policy:policyId(c),data:digest(keys.data),escrow:digest(keys.escrow)});
}
export async function archive(s,path,keys,stamp,witness) {
  const c=s.config;
  checkKeys(c);
  validateCustodians(c,keys);
  distinctKeys(c.root,witness,c.catalog.signing,c.release,c.review);
  checkStore(s,stamp,witness,true);
  requireThat(policyId(c)===stamp.policy);
  const local=dirname(c.database);
  privatePath(local);
  const context=binding(c,keys,stamp), staging=destinations(path);
  let scratch;
  try {
    scratch=mkdtempSync(join(local,'.shield-copy-'));
    const copy=join(scratch,'store.db');
    await backup(s.db,copy);
    checkCopy(copy,{...c,publishing:true},stamp,witness);
    const data=await sealPart(staging.tmp,'data',createReadStream(copy),keys.data,context);
    const payload=Buffer.from(encode({indexKey:c.indexKey,decrypt:c.decrypt}));
    let escrow;
    try {
      requireThat(payload.length<=16_000_000);
      escrow=await sealPart(staging.tmp,'escrow',Readable.from([payload]),keys.escrow,context);
    } finally {payload.fill(0);}
    rmSync(scratch,{recursive:true});
    scratch=null;
    const manifest=signed('archive',{context,data,escrow},c.signing);
    writeFileSync(join(staging.tmp,'manifest.json'),encode(manifest),{mode:0o600,flag:'wx',flush:true});
    checkStore(s,stamp,witness,true);
    staging.commit();
  } finally {
    staging.discard();
    if(scratch) rmSync(scratch,{recursive:true,force:true});
  }
}
// Latest witnessed policy is supplied by the independent operator, never by the archive.
// Restoring an older snapshot without a complete intervening journal is prohibited.
export async function restore(dir,path,policy,keys,stamp,witness) {
  privatePath(dir);
  privatePath(join(dir,'manifest.json'),true);
  checkStamp(stamp,policy.root,witness);
  distinctKeys(policy.root,policy.catalog.signing,policy.review,policy.release,witness);
  verifyCatalog(policy.catalog,policy.root,stamp.at);
  const manifest=JSON.parse(readFileSync(join(dir,'manifest.json'),'utf8'));
  exact(manifest,'context data escrow signature');
  authentic('archive',manifest,policy.catalog.signing);
  const pubs={data:publicOf(keys.data),escrow:publicOf(keys.escrow)};
  const {context}=manifest;
  const secrets=await unseal(dir,'escrow',manifest.escrow,keys.escrow,context);
  exact(secrets,'indexKey decrypt');
  const c={...policy,...secrets,enabled:false,publishing:false,requireValidation:true,floor:stamp.floor};
  validateCustodians(c,pubs);
  requireThat(policyId(c)===stamp.policy && context===binding(c,pubs,stamp));
  const stage=destinations(path);
  try {
    const file=join(stage.tmp,'store.db');
    await unseal(dir,'data',manifest.data,keys.data,context,file);
    // Verify historical releases privately even while public delivery is disabled.
    checkCopy(file,{...c,publishing:true},stamp,witness);
    sync(file);
    writeFileSync(join(stage.tmp,'sealed-state.json'),encode({...secrets,floor:stamp.floor,
      enabled:false,publishing:false}),{flag:'wx',mode:0o600,flush:true});
    stage.commit();
  } finally {stage.discard();}
}
