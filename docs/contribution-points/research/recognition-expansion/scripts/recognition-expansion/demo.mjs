// Run only with synthetic keys and data. Nothing is written to a ledger or repository.
import { performance } from 'node:perf_hooks';
import { CATALOGUE, ROUTES, FROZEN } from '../../lib/recognition/expansion/routes.mjs';
import { world, makePacket, review, total, positiveRows } from '../../tests/fixtures/recognition-expansion-fixtures.mjs';
const w=world(),start=performance.now();
const packets=Object.keys(ROUTES).map(category=>makePacket(w,category));
const result=review(w,packets);
if(result.status!=='complete-shadow-review'||positiveRows(result).length!==45||total(result)!==13500)throw new Error('incomplete synthetic demonstration');
const alias=makePacket(w,'A11',{label:'alternate form of same achievement'}),a=packets.find(p=>p.frontier.body.domainDigest===alias.frontier.body.domainDigest);
const duplicate=review(w,[a,alias]);
const competing=makePacket(w,'B02',{achievementDigest:a.comparison.body.achievementDigest});
const conflict=review(w,[a,competing]);
const exceptional=review(w,[makePacket(w,'A11',{count:5})]);
const out={mode:'synthetic-shadow-only',categories:CATALOGUE.length,frozenDelegates:Object.keys(FROZEN).length,expandedRoutes:Object.keys(ROUTES).length,hypotheticalPools:positiveRows(result).length,hypotheticalMinor:total(result),earnedMinor:0,issuanceEnabled:false,duplicateRoute:{records:duplicate.records.map(x=>x.status).sort(),hypotheticalMinor:total(duplicate)},conflictingScopes:{records:conflict.records.map(x=>x.status).sort(),hypotheticalMinor:total(conflict)},exceptionalMinor:total(exceptional),elapsedLocalMs:Math.round(performance.now()-start),note:'Fictional evidence and rates. Not real valuation, native integration or AC-02 qualification.'};
console.log(JSON.stringify(out,null,2));
