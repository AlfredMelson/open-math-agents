// Offline classification of already retained, minimized metadata. No file or
// network access. Evidence keys are opaque digests supplied by the custodian.
import {exact,hash,hex,requireThat} from './protocol.mjs';

const sources=new Set(['pr','receipt','queue','recognition']);
const positive=x=>Number.isSafeInteger(x)&&x>0;

// A member is a path within an immutable revision, not the whole batch. A
// missing revision starts its own unresolved case. No join on handle alone.
export function classifyHistory(observations) {
  const cases=new Map(), seen=new Set();
  for(const entry of observations) {
    exact(entry,'source reference member revision owner artifact earliest latest landed evidence');
    const {source,reference,member,revision,owner,artifact,earliest,latest,landed,evidence}=entry;
    requireThat(sources.has(source) && [reference,member,evidence].every(hex) &&
      [revision,owner,artifact].every(v=>v===null||hex(v)) &&
      [earliest,latest,landed].every(v=>v===null||positive(v)));
    // A ledger merge, run, requeue or observation is not a filing clock.
    if(source==='queue'||source==='recognition') requireThat(earliest===null && latest===null);
    const id=hash('historical-member',[reference,member,revision]);
    const key=hash('historical-observation',entry);
    if(seen.has(key)) continue;
    seen.add(key);
    const rows=cases.get(id)??[];
    rows.push(entry);
    cases.set(id,rows);
  }
  const result=[];
  for(const [id,rows] of cases) {
    const values=field=>new Set(rows.map(r=>r[field]).filter(v=>v!==null));
    const admissions=rows.filter(x=>x.source==='receipt'||x.source==='pr');
    const complete=admissions.filter(r=>r.revision && r.owner && r.artifact && r.earliest && r.latest);
    const recognized=rows.some(x=>x.source==='recognition');
    const lower=[...values('earliest')],upper=[...values('latest')],merged=[...values('landed')];
    const contradictory=values('owner').size>1 || values('artifact').size>1 ||
      merged.length>1 || (lower.length>0 && Math.max(...lower)>Math.min(...upper,...merged));
    const status=contradictory?'conflict':!complete.length?'insufficient':
      complete.length!==admissions.length?'partial':'bounded';
    // Keep the broadest supported interval. Even partial evidence can widen it
    // or force review. A merge-only upper bound cannot create an admission.
    const interval=status==='bounded' ? [Math.min(...lower),Math.max(...upper)] : null;
    result.push({id,status,interval,recognized,queue:rows.some(x=>x.source==='queue'),
      evidence:[...values('evidence')].sort(),action:contradictory?'independent_review':
        status==='bounded'?'retain_for_resolver':'preserve_hold'});
  }
  return {cases:result.sort((a,b)=>a.id<b.id?-1:1),postingAuthorized:false};
}
