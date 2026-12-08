// Bounded client-side representation guard. The certified SQL reader, not this
// shape check, authenticates the original decisions and ownership custody.
const digest = /^[a-f0-9]{64}$/u;
const actor = /^github:[1-9][0-9]{0,19}$/u;
const maxActor = BigInt('18446744073709551615');
const exact=(v:unknown,keys:string):v is Record<string,unknown>=>!!v&&typeof v==='object'&&!Array.isArray(v)&&Object.keys(v).length===keys.split(' ').length&&keys.split(' ').every(k=>Object.hasOwn(v,k));
const dg=(v:unknown):v is string=>typeof v==='string'&&digest.test(v);
const validActor=(v:unknown):v is string=>typeof v==='string'&&actor.test(v)&&BigInt(v.slice(7))<=maxActor;
const money=(n:bigint)=>`${n/BigInt(100)}.${String(n%BigInt(100)).padStart(2,'0')}`;
const LABELS=['Original ownership allocation','Corrected ownership allocation'];
const SUMMARY='Synthetic ownership rehearsal. Historical allocations are decision records, not current balances. No award was issued.';
const ROLE='Current synthetic beneficiary';
function labelled(value:unknown):boolean {
 return !!value&&typeof value==='object'&&LABELS.includes(String((value as Record<string,unknown>).label));
}
export function isOwnershipRecord(record:Record<string,unknown>):boolean {
 const v=record.valuation as Record<string,unknown>|null;
 return record.summary===SUMMARY||Array.isArray(record.contributors)&&record.contributors.some(p=>p?.role===ROLE)||Array.isArray(record.evidence)&&record.evidence.some(labelled)||!!v&&Array.isArray(v.explanation)&&v.explanation.some(labelled);
}
export function validOwnershipRecord(record:Record<string,unknown>):boolean {
 const value=record.valuation;
 if(!exact(value,'amountMinor band policyRevision policyDigest evidenceDigest resultDigest ruleId allocations explanation')||record.summary!==SUMMARY||record.provenance!=='synthetic'||record.earned!==false||
  !dg(value.resultDigest)||!dg(value.evidenceDigest)||typeof value.amountMinor!=='number'||!Number.isSafeInteger(value.amountMinor)||value.amountMinor<=0||
  !Array.isArray(value.allocations)||!Array.isArray(value.explanation)||!Array.isArray(record.contributors)||!Array.isArray(record.evidence))return false;
 const corrected=record.status==='corrected',n=corrected?2:1,amount=BigInt(value.amountMinor);
 if(!(corrected&&record.accounting==='corrected'||record.status==='recognized'&&record.accounting==='disabled')||record.evidence.length!==n||value.explanation.length!==n+1||record.contributors.length<1||record.contributors.length>20||value.allocations.length!==record.contributors.length)return false;
 let lastActor='';const current:string[]=[];
 for(let i=0;i<value.allocations.length;i++){
  const a=value.allocations[i],p=record.contributors[i],k=BigInt(value.allocations.length);
  if(!exact(a,'contributorId amountMinor')||!validActor(a.contributorId)||a.contributorId<=lastActor||typeof a.amountMinor!=='number'||!Number.isSafeInteger(a.amountMinor)||a.amountMinor<=0||BigInt(a.amountMinor)!==amount/k+BigInt(BigInt(i)<amount%k)||
    !exact(p,'id handle role')||p.id!==a.contributorId||p.handle!=='fixture-'+a.contributorId.slice(7)||p.role!==ROLE)return false;
  lastActor=a.contributorId;current.push(`${a.contributorId}=${money(BigInt(a.amountMinor))}`);
 }
 const refs=new Set<string>(),valuations=new Set<string>();let oldShares='';
 for(let i=0;i<n;i++){
  const label=LABELS[i],h=record.evidence[i],e=value.explanation[i];
  if(!exact(h,'id label summary url')||!dg(h.id)||refs.has(h.id)||h.label!==label||h.url!==null||typeof h.summary!=='string'||!exact(e,'label detail')||e.label!==label||typeof e.detail!=='string'||e.detail.length>800)return false;
  const ref=new RegExp(`^Exact movement ${h.id}; valuation ([a-f0-9]{64})\\.$`,'u').exec(h.summary);
  if(!ref||valuations.has(ref[1])||(i===n-1&&ref[1]!==value.resultDigest))return false;
  refs.add(h.id);valuations.add(ref[1]);
  const prefix=`${money(amount)} hypothetical points; allocations: `;
  if(!e.detail.startsWith(prefix)||!e.detail.endsWith('.'))return false;
  const list=e.detail.slice(prefix.length,-1);const parts=list.split(', ');if(parts.length<1||parts.length>20)return false;
  let previous='';const k=BigInt(parts.length);
  for(let j=0;j<parts.length;j++){
   const share=/^(github:[1-9][0-9]{0,19})=(0|[1-9][0-9]{0,13})\.([0-9]{2})$/u.exec(parts[j]);
   if(!share||!validActor(share[1])||share[1]<=previous)return false;
   const minor=BigInt(share[2])*BigInt(100)+BigInt(share[3]);if(minor<=BigInt(0)||minor!==amount/k+BigInt(BigInt(j)<amount%k))return false;previous=share[1];
  }
  if(i===n-1&&list!==current.join(', '))return false;
  if(i===1&&oldShares===list)return false;oldShares=list;
 }
 const last=value.explanation[n];return exact(last,'label detail')&&last.label==='Point status'&&last.detail==='Synthetic shadow movement. No award was issued.';
}
