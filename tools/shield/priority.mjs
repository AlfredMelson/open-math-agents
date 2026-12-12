// Evidence for the existing adjudicator. Never a score, transfer, entitlement or authorization to pay.
import {authentic, exact, hash, hex, requireThat} from './protocol.mjs';

const channels=['pr','site','shadow','admin','historical','manual','batch','agent','webhook'];
const good = new Set(['verified','published']);
const done = new Set(['invalid','withdrawn']);

// Qualified historical adapters supply signed, cumulative, per-scope cuts. Missing records,
// disputed provenance and incomparable clocks preserve a hold; no guesses from Git dates.
export function reconcile(scope, local, cuts, reviewer, now=Date.now()) {
  const relevant=local.filter(x=>x.scope===scope).sort((a,b)=>a.seq-b.seq);
  const observations=new Map(), holds=new Set();
  let prev='0'.repeat(64), through=0;
  if(!cuts.length) holds.add('coverage');
  for(const cut of cuts) {
    exact(cut,'scope prev through complete records signature');
    authentic('history',cut,reviewer);
    requireThat(cut.scope===scope && cut.prev===prev && Number.isSafeInteger(cut.through) &&
      cut.through>=through && cut.through<=now && Array.isArray(cut.records));
    const seen=new Set();
    for(const entry of cut.records) {
      exact(entry,'source reference revision owner verdict earliest latest evidence');
      requireThat(channels.includes(entry.source) && [entry.reference,entry.revision,entry.owner,entry.evidence].every(hex)
        && ['unknown','verified','withdrawn','invalid','pending'].includes(entry.verdict));
      const key=[entry.source,entry.reference,entry.revision].join('/');
      if(seen.has(key)) holds.add('duplicate');
      seen.add(key);
      const old=observations.get(key);
      if(old && (old.owner!==entry.owner || old.evidence!==entry.evidence ||
        (['verified','invalid','withdrawn'].includes(old.verdict) && old.verdict!==entry.verdict))) holds.add('conflict');
      if(!Number.isSafeInteger(entry.earliest) || !Number.isSafeInteger(entry.latest) ||
         entry.earliest<1 || entry.earliest>entry.latest || entry.latest>cut.through ||
         (old && (old.latest<entry.earliest || old.earliest>entry.latest))) holds.add('clock');
      if(entry.verdict==='withdrawn' && old?.verdict==='verified') holds.add('correction');
      observations.set(key,{...entry,earliest:Math.min(entry.earliest,old?.earliest??Infinity),
        latest:Math.max(entry.latest,old?.latest??0)});
    }
    for(const key of observations.keys()) if(!seen.has(key)) holds.add('missing');
    prev=hash('cut',cut);
    through=cut.through;
  }
  const verified=relevant.filter(x=>good.has(x.state));
  const first=verified[0];
  const pending=relevant.filter(x=>!good.has(x.state) && !done.has(x.state) && (!first || x.seq<first.seq));
  if(pending.length) holds.add('earlier_pending');
  if(now-through>300_000 || !first || !Number.isSafeInteger(first.received) || first.received+60_000>through ||
      cuts.at(-1)?.complete!==true) holds.add('coverage');
  // Do not turn a verified historical first, a shadow observation, or a tie into a silent transfer.
  const rivals=[...observations.values()].filter(x=>!done.has(x.verdict));
  if(rivals.some(x=>!first || x.earliest<=first.received+60_000)) holds.add('cross_path');
  return {
    candidate:first?.id??null, provisional:holds.size>0, holds:[...holds],
    escalate:pending.filter(x=>now-x.received>=86400000).map(x=>x.id),
    eligible:verified.map(x=>x.id), external:rivals.map(x=>x.reference), checkpoint:prev,
  };
}
