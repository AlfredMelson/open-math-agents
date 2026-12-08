// A revision history is admitted only by the authenticated, independently
// reconciled reader. This validator independently enforces bounded shape and
// current allocation conservation; it is not an award or signature verifier.
const digest = /^[a-f0-9]{64}$/u;
const actor = /^github:[1-9][0-9]{0,19}$/u;
const ordinary: Record<string,number> = {limited:50,substantive:300,material:1000,major:2000};
const exact=(v:unknown,keys:string):v is Record<string,unknown> => !!v && typeof v==='object' && !Array.isArray(v) && Object.keys(v).length===keys.split(' ').length && keys.split(' ').every(k=>Object.hasOwn(v,k));
const str=(v:unknown,max:number):v is string=>typeof v==='string' && v.length>0 && v.length<=max;
const dg=(v:unknown):v is string=>typeof v==='string' && digest.test(v);
const minor=(v:unknown):v is number=>typeof v==='number' && Number.isSafeInteger(v) && v>=0;
const format=(v:number)=>`${BigInt(v)/BigInt(100)}.${String(BigInt(v)%BigInt(100)).padStart(2,'0')}`;
export function isRevisionHistory(value:unknown):boolean {
 if(!value||typeof value!=='object')return false;
 const v=value as Record<string,unknown>;
 return v.band==='reversed'||(Array.isArray(v.explanation)&&v.explanation[0]?.label==='Original hypothetical award');
}
export function validRevisionHistory(record:Record<string,unknown>,category:string,value:unknown,ids:ReadonlySet<string>,policies:ReadonlyMap<string,string>,categories:ReadonlySet<string>):boolean {
 if(!exact(value,'amountMinor band policyRevision policyDigest evidenceDigest resultDigest ruleId allocations explanation') ||
  typeof record.id!=='string'||!/^expanded:[a-f0-9]{64}$/u.test(record.id)||!categories.has(category)||
  record.provenance!=='synthetic'||record.earned!==false||record.status!=='corrected'||record.accounting!=='corrected'||
  value.ruleId!=='expansion-'+category.toLowerCase()+'-v1'||!dg(value.policyDigest)||!dg(value.evidenceDigest)||!dg(value.resultDigest)||
  typeof value.policyRevision!=='string'||policies.get(value.policyDigest)!==value.policyRevision||!minor(value.amountMinor)||
  typeof value.band!=='string'||!Array.isArray(value.allocations)||!Array.isArray(value.explanation)||
  !Array.isArray(record.evidence)||ids.size<1||ids.size>20||[...ids].some(a=>!actor.test(a)||BigInt(a.slice(7))>BigInt('18446744073709551615')))return false;
 const a=value.amountMinor,band=value.band;
 if(band==='reversed'?a!==0:band==='exceptional'?a<=2000:!Object.hasOwn(ordinary,band)||ordinary[band]!==a)return false;
 const allocations=value.allocations; if(a===0?allocations.length!==0:allocations.length<1||allocations.length>ids.size)return false;
 const n=allocations.length;let previous='';let sum=0;const shares:string[]=[];
 for(let i=0;i<n;i++){
  const s=allocations[i];if(!exact(s,'contributorId amountMinor')||typeof s.contributorId!=='string'||!ids.has(s.contributorId)||s.contributorId<=previous||!minor(s.amountMinor)||s.amountMinor<=0||BigInt(s.amountMinor)!==BigInt(a)/BigInt(n)+BigInt(i<Number(BigInt(a)%BigInt(n))))return false;
  previous=s.contributorId;sum+=s.amountMinor;shares.push(`${s.contributorId}=${format(s.amountMinor)}`);
 }
 if(sum!==a)return false;
 const e=value.explanation,history=record.evidence;
 if(e.length<3||e.length>8||history.length!==e.length-1)return false;
 const historicalActors = new Set<string>();
 let firstAmount: bigint | null = null;
 for(let i=0;i<history.length;i++){
  const label=i===0?'Original hypothetical award':`Revision ${i}`;
  const r=e[i],h=history[i];
  if(!exact(r,'label detail')||r.label!==label||!str(r.detail,800)||!exact(h,'id label summary url')||!dg(h.id)||h.label!==label||h.url!==null||!str(h.summary,800)||!new RegExp(`^Exact movement ${h.id}; valuation [a-f0-9]{64}\\.$`,'u').test(h.summary))return false;
  const parsed = /^(0|[1-9][0-9]{0,13})\.([0-9]{2}) hypothetical points; allocations: (.+)\.$/u.exec(r.detail);
  if(!parsed)return false;
  const amount=BigInt(parsed[1])*BigInt(100)+BigInt(parsed[2]);
  if(amount>BigInt(Number.MAX_SAFE_INTEGER)||(!i&&amount===BigInt(0))||(i<history.length-1&&amount===BigInt(0)))return false;
  if(firstAmount===null)firstAmount=amount;
  if(amount>firstAmount)return false;
  if(parsed[3]==='none'){if(amount!==BigInt(0))return false;continue;}
  const parts=parsed[3].split(', ');let total=BigInt(0),lastActor='';
  if(!parts.length||parts.length>ids.size||amount===BigInt(0))return false;
  for(let j=0;j<parts.length;j++){
   const share=/^(github:[1-9][0-9]{0,19})=(0|[1-9][0-9]{0,13})\.([0-9]{2})$/u.exec(parts[j]);
   if(!share||!ids.has(share[1])||share[1]<=lastActor)return false;
   const n=BigInt(share[2])*BigInt(100)+BigInt(share[3]);
   if(n<=BigInt(0)||n!==amount/BigInt(parts.length)+BigInt(BigInt(j)<amount%BigInt(parts.length)))return false;
   total+=n;lastActor=share[1];historicalActors.add(lastActor);
  }
  if(total!==amount)return false;
 }
 if(new Set(history.map(h=>h.id)).size!==history.length||historicalActors.size!==ids.size)return false;
 const last=history.at(-1),head=e[e.length-2],end=e.at(-1);
 return last.summary===`Exact movement ${last.id}; valuation ${value.resultDigest}.`&&head.detail===`${format(a)} hypothetical points; allocations: ${shares.join(', ')||'none'}.`&&
  exact(end,'label detail')&&end.label==='Point status'&&end.detail==='Synthetic shadow movement. No award was issued.';
}
