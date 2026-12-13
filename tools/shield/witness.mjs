// The witness stores signed heads, never files, identities, paths or per-action data.
// Its key and journal belong on a distinct host. A caller must pin the latest known stamp.
import {openSync, closeSync, fsyncSync, lstatSync, writeFileSync, readFileSync,
  linkSync, unlinkSync, readdirSync} from 'node:fs';
import {join} from 'node:path';
import {digest, exact, signed, authentic, hash, hex, encode, requireThat, verifyLog,
  distinctKeys, random, verifyCatalog} from './protocol.mjs';

const zero='0'.repeat(64);
const tables=['events','reviews','requests','releases','expired','legacy_holds'];
const number=n=>Number.isSafeInteger(n) && n>=0;
const stampId=v=>v ? hash('witness-id',v) : zero;
export function validateFloor(f) {
  exact(f,'seq chain actions');
  requireThat(number(f.seq) && hex(f.chain) && (f.seq===0)===(f.chain===zero));
  exact(f.actions,tables.join(' '));
  for (const t of tables) {
    const a=f.actions[t];
    exact(a,'count digest');
    requireThat(number(a.count) && hex(a.digest) && (a.count===0)===(a.digest===digest('')));
  }
  requireThat(f.actions.events.count>=f.seq);
}
export function checkStamp(stamp,root,witness) {
  distinctKeys(root,witness);
  exact(stamp,'root witness serial previous at observed floor policy epoch catalog signature');
  authentic('witness',stamp,witness);
  requireThat(stamp.root===digest(root) && stamp.witness===digest(witness) &&
    number(stamp.epoch) && hex(stamp.catalog) && number(stamp.serial) && stamp.serial>0 && hex(stamp.previous) && hex(stamp.policy) &&
    (stamp.serial===1)===(stamp.previous===zero) && number(stamp.at) && number(stamp.observed) &&
    Math.abs(stamp.observed-stamp.at)<=300000);
  validateFloor(stamp.floor);
  return stamp.floor;
}
export function policyId(c) {
  return hash('custody-policy',{root:digest(c.root),catalog:hash('catalog-id',c.catalog),
    index:digest(c.indexKey),review:digest(c.review),release:digest(c.release),
    revoked:[...c.revoked].sort(),images:c.images,archives:c.archives??[]});
}
// The caller must consult a separately held latest head. A local signature cannot prove freshness.
export function checkStore(s,stamp,witness,exactHead=false) {
  const c=s.config;
  requireThat(!c.revoked.includes(digest(witness)));
  distinctKeys(witness,c.root,c.catalog.signing,c.release,c.review);
  const f=checkStamp(stamp,c.root,witness);
  const got=s.recovery(exactHead?undefined:f.actions);
  requireThat(encode(got.actions)===encode(f.actions) && got.seq>=f.seq &&
    (!exactHead || (got.seq===f.seq && got.chain===f.chain)) &&
    (f.seq===0 || s.get('SELECT chain FROM receipts WHERE seq=?',f.seq)?.chain===f.chain));
  return f;
}
// Export a consistent checkpoint over the receipt chain and the private action floor.
// The witness verifies the actual chain extension. Action hashes are service attestations.
export function proposal(s,prior,witness) {
  return s.transaction(()=>{
    const c=s.config;
    const floor=prior ? checkStore(s,prior,witness) : {seq:0,chain:zero};
    // A quiesced operator must be able to witness withdrawals while intake is closed.
    s.guard();
    const catalog=verifyCatalog(c.catalog,c.root);
    requireThat([c.root,catalog.signing,catalog.encryption].every(k=>!c.revoked.includes(digest(k))));
    requireThat(!c.revoked.includes(digest(witness)));
    distinctKeys(witness,c.root,catalog.signing,c.release,c.review);
    const entries=s.all('SELECT seq,leaf,chain FROM receipts WHERE seq>? ORDER BY seq LIMIT 100001',floor.seq);
    requireThat(entries.length<=100000);
    const head=s.recovery(),at=Date.now();
    // Reject a local clock step across a witnessed boundary, including the first
    // admission after an empty checkpoint. No per-receipt clock leaves this host.
    if(entries.length) requireThat(
      s.get('SELECT received FROM receipts WHERE seq=?',floor.seq+1).received>=(prior?.at??0) &&
      s.get('SELECT received FROM receipts WHERE seq=?',head.seq).received<=at);
    const checkpoint=signed('checkpoint',{seq:head.seq,chain:head.chain,at,
      catalog:hash('catalog-id',catalog)},c.signing);
    const record=signed('snapshot',{checkpoint,previous:stampId(prior),floor:head,
      policy:policyId(c),witness:digest(witness)},c.signing);
    return {catalog,record,entries};
  });
}
export function attest(packet,prior,root,witness,privateKey,now=Date.now()) {
  exact(packet,'catalog record entries');
  const {catalog,record,entries}=packet;
  distinctKeys(root,witness,catalog.signing);
  const from=prior ? checkStamp(prior,root,witness) : {seq:0,chain:zero};
  exact(record,'checkpoint previous floor policy witness signature');
  const {checkpoint,floor,previous,policy}=record;
  exact(checkpoint,'seq chain at catalog signature');
  requireThat(Array.isArray(entries) && entries.length<=100000);
  verifyLog(entries,checkpoint,catalog,root,from);
  authentic('snapshot',record,catalog.signing);
  if(prior) requireThat(catalog.from>prior.epoch ||
    (catalog.from===prior.epoch && checkpoint.catalog===prior.catalog));
  validateFloor(floor);
  requireThat(record.witness===digest(witness) && previous===stampId(prior) &&
    checkpoint.chain===floor.chain && checkpoint.seq===floor.seq &&
    Math.abs(checkpoint.at-now)<=300000 && checkpoint.at>=(prior?.at??0) && now>=(prior?.observed??0));
  for(const name of tables) {
    const a=from.actions?.[name],b=floor.actions[name];
    if(a) requireThat(b.count>a.count || (b.count===a.count && b.digest===a.digest));
  }
  const stamp=signed('witness',{root:digest(root),witness:digest(witness),serial:(prior?.serial??0)+1,
    previous,at:checkpoint.at,observed:now,floor,policy,epoch:catalog.from,catalog:checkpoint.catalog},privateKey);
  checkStamp(stamp,root,witness);
  return stamp;
}
export function inclusion(receipt,entries,stamp,root,witness,before) {
  // Caller verifies the receipt signature against its catalogue first.
  const floor=checkStamp(stamp,root,witness);
  requireThat(receipt.received<=stamp.at && receipt.seq<=floor.seq && entries.length>0);
  if(before) {
    const prior=checkStamp(before,root,witness);
    requireThat(stamp.previous===stampId(before) && stamp.serial===before.serial+1 &&
      prior.seq<receipt.seq && receipt.received>=before.at);
  }
  let chain=receipt.prev, seq=receipt.seq-1;
  for(const row of entries) {
    requireThat(row.seq===++seq && hex(row.leaf) &&
      (seq!==receipt.seq || row.leaf===hash('leaf',receipt)));
    chain=hash('link',{seq,prev:chain,leaf:row.leaf});
    requireThat(row.chain===chain);
  }
  requireThat(chain===floor.chain && seq===floor.seq);
}
export function recordWitness(dir,packet,authority) {
  const {root,witness,privateKey,last}=authority;
  const st=lstatSync(dir);
  requireThat(st.isDirectory() && st.uid===process.getuid() && !(st.mode&0o077) && hex(last));
  const names=readdirSync(dir).filter(n=>n.endsWith('.stamp')).sort();
  let prior=null;
  for (const [i,name] of names.entries()) {
    requireThat(name===String(i+1).padStart(16,'0')+'.stamp');
    const next=JSON.parse(readFileSync(join(dir,name),'utf8'));
    checkStamp(next,root,witness);
    requireThat(next.serial===i+1 && next.previous===stampId(prior));
    prior=next;
  }
  requireThat(stampId(prior)===last);
  const stamp=attest(packet,prior,root,witness,privateKey);
  if(authority.policy!==undefined) requireThat(stamp.policy===authority.policy);
  const tmp=join(dir,'.'+random()),dest=join(dir,String(stamp.serial).padStart(16,'0')+'.stamp');
  writeFileSync(tmp,encode(stamp),{mode:0o600,flag:'wx',flush:true});
  try {
    linkSync(tmp,dest); // concurrent pollers cannot both publish a successor
    const fd=openSync(dir,'r');
    try {fsyncSync(fd);} finally {closeSync(fd);}
  } finally {unlinkSync(tmp);}
  return {stamp,last:stampId(stamp)};
}
