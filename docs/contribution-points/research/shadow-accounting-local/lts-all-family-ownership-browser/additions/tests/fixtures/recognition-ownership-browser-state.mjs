import assert from 'node:assert/strict';
const digest=/^[a-f0-9]{64}$/u;
const id=/^[a-z0-9][a-z0-9_.:-]{0,159}$/u;
const actor=/^github:[1-9][0-9]{0,19}$/u;
export const workPath=work=>{assert.match(work,id);return '/contributions/'+encodeURIComponent(work)};
export const handle=who=>{assert.match(who,actor);return 'fixture-'+who.slice(7)};
export const points=minor=>{assert.ok(Number.isSafeInteger(minor)&&minor>=0);return `${Math.floor(minor/100)}.${String(minor%100).padStart(2,'0')}`};
export const normalize=s=>s.replace(/\s+/gu,' ').trim();
const ordered=rows=>[...rows].sort((a,b)=>a.id<b.id?-1:a.id>b.id?1:0);
export function selected(state,view,selector=null,status=null){
 assert.ok(['list','work','contributor','target'].includes(view));assert.equal(selector===null,view==='list');
 return ordered(state.records.filter(r=>(view==='list'||(view==='work'?r.id===selector:view==='target'?r.targetId===selector:r.contributors.some(p=>p.handle===selector)))&&(!status||r.status===status)));
}
export function query(view,selector=null,{check=false,limit=view==='work'?1:4}={}){
 assert.ok(['list','work','contributor','target'].includes(view));assert.equal(selector===null,view==='list');assert.ok(Number.isInteger(limit)&&limit>=1&&limit<=20);if(view==='work')assert.equal(limit,1);
 const q=new URLSearchParams({view,limit:String(limit)});if(selector!==null)q.set('id',selector);if(check)q.set('check','1');return q;
}
export function verifyCut(actual,expected,now=Date.now()){
 assert.deepEqual(actual,expected,'Different certified cut');assert.ok(Number.isSafeInteger(actual.epoch)&&actual.epoch>0&&Number.isSafeInteger(actual.generation)&&actual.generation>0&&digest.test(actual.digest));assert.ok(Date.parse(actual.expiresAt)>now,'Expired certified cut');
}
function parseHistory(detail,amount){
 const prefix=`${points(amount)} hypothetical points; allocations: `;assert.ok(detail.startsWith(prefix)&&detail.endsWith('.'),'Wrong historical award amount');const entries=detail.slice(prefix.length,-1).split(', ');const out={};
 for(const row of entries){const m=/^(github:[1-9][0-9]{0,19})=(0|[1-9][0-9]*)\.([0-9]{2})$/u.exec(row);assert.ok(m,'Wrong historical share');assert.ok(!Object.hasOwn(out,m[1]));const n=Number(m[2])*100+Number(m[3]);assert.ok(Number.isSafeInteger(n)&&n>0);out[m[1]]=n;}
 assert.equal(Object.values(out).reduce((a,b)=>a+b,0),amount);return out;
}
export function verifyState(state,now=Date.now()){
 assert.equal(state.stage,1);assert.equal(state.earned,false);assert.deepEqual([state.recordCount,state.corrected,state.movements,state.currentShares,state.totalMinor],[52,4,56,104,20130]);verifyCut(state.cut,state.cut,now);
 assert.equal(state.records.length,52);assert.equal(new Set(state.records.map(r=>r.id)).size,52);const families=new Set(),moves=new Set(),results=new Set(),balances={},former=new Set(),current=new Set();let minor=0,shares=0,corrected=0;
 for(const r of state.records){
  assert.match(r.id,id);const v=r.valuation,n=r.status==='corrected'?2:1;assert.equal(r.earned,false);assert.equal(r.provenance,'synthetic');assert.equal(r.status,n===2?'corrected':'recognized');assert.equal(r.accounting,n===2?'corrected':'disabled');assert.ok(Number.isSafeInteger(v.amountMinor)&&v.amountMinor>0);assert.match(v.resultDigest,digest);assert.ok(!results.has(v.resultDigest));results.add(v.resultDigest);
  assert.deepEqual(v.allocations.map(a=>a.contributorId),r.contributors.map(p=>p.id));assert.equal(new Set(r.contributors.map(p=>p.id)).size,r.contributors.length);assert.ok(r.contributors.length>0&&r.contributors.length<=20);const present={};
  for(const a of v.allocations){assert.ok(Number.isSafeInteger(a.amountMinor)&&a.amountMinor>0);present[a.contributorId]=a.amountMinor;balances[a.contributorId]=(balances[a.contributorId]??0)+a.amountMinor;shares++;}
  for(const p of r.contributors){assert.equal(p.handle,handle(p.id));assert.equal(p.role,'Current synthetic beneficiary');}
  assert.equal(Object.values(present).reduce((a,b)=>a+b,0),v.amountMinor);minor+=v.amountMinor;
  assert.equal(r.evidence.length,n);assert.equal(v.explanation.length,n+1);let prior=null;
  for(let i=0;i<n;i++){const e=r.evidence[i],ex=v.explanation[i],label=i===0?'Original ownership allocation':'Corrected ownership allocation';assert.match(e.id,digest);assert.ok(!moves.has(e.id));moves.add(e.id);assert.equal(e.label,label);assert.equal(e.url,null);assert.equal(ex.label,label);const m=new RegExp(`^Exact movement ${e.id}; valuation ([a-f0-9]{64})\\.$`,'u').exec(e.summary);assert.ok(m);const h=parseHistory(ex.detail,v.amountMinor);
   if(i===n-1){assert.equal(m[1],v.resultDigest);assert.deepEqual(h,present);}if(i===0)prior=h;
  }
  assert.deepEqual(v.explanation.at(-1),{label:'Point status',detail:'Synthetic shadow movement. No award was issued.'});
  if(n===2){corrected++;const family=r.id.split(':')[0];assert.ok(!families.has(family));families.add(family);const old=Object.keys(prior).filter(a=>!Object.hasOwn(present,a)),added=Object.keys(present).filter(a=>!Object.hasOwn(prior,a));assert.ok(old.length&&added.length,'No real ownership transfer');for(const a of old)former.add(a);for(const a of Object.keys(present))current.add(a);}
 }
 assert.deepEqual([...families].sort(),['e01m','e02','expanded','mathematical']);assert.deepEqual([corrected,moves.size,shares,minor],[4,56,104,20130]);assert.deepEqual(balances,state.balances);assert.deepEqual([...former].sort(),state.formerActors);assert.deepEqual([...current].sort(),state.currentActors);return state;
}
export function verifyScoped(payload,state,view,selector,limit=4){
 assert.ok(view==='target'||view==='contributor');assert.equal(payload.schema,'lts.recognition.public.v4');assert.equal(payload.mode,'recognition');verifyCut(payload.cut,state.cut);const want=selected(state,view,selector);assert.deepEqual(payload.records,want.slice(0,limit));assert.equal(payload.nextCursor===null,want.length<=limit);if(payload.nextCursor!==null)assert.match(payload.nextCursor,/^[a-zA-Z0-9_-]+$/u);
}
