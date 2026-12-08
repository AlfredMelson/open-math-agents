import assert from 'node:assert/strict';
import test from 'node:test';
import { descriptor } from './fixtures/recognition-unified-cut-fixture.mjs';
import { overlapFixture } from './fixtures/recognition-overlap-priority-fixture.mjs';
import { pinPriority,prepareOverlapCut } from '../lib/recognition/expansion/overlap-priority.mjs';
import { sha256 } from '../lib/recognition/expansion/wire.mjs';
const h=x=>sha256(String(x));
const ds=()=>[descriptor(0,{ordinal:40}),descriptor(1,{ordinal:45}),descriptor(2,{ordinal:80})];
const ex=[h('exp1'),h('exp2'),h('exp3')];
test('earlier unverified admission remains represented and wins after the next cut',()=>{
 const w=overlapFixture(ds(),ex);assert.ok(w.cuts.every(c=>c.status==='prepared-overlap-cut'));assert.equal(w.pins[0].body.decisions.find(x=>x.effectDigest===ds()[1].effectDigest).status,'held');
 const s=JSON.parse(w.cuts[1].wire).entries[0].selection;assert.equal(s.admittedFrom,45);assert.equal(s.actorId,'github:101');assert.deepEqual(s.verificationTimes,[90]);assert.equal(w.pins[1].body.parentPriorityDigest,w.pins[0].digest);
});
test('three pins preserve parent identity and reserve earlier unsettled effects',()=>{const w=overlapFixture(ds(),ex);assert.equal(w.cuts.length,3);assert.equal(w.pins[2].body.parentPriorityDigest,w.pins[1].digest);assert.equal(w.cuts[2].entryCount,1);});
test('omitted earlier admission prevents successor',()=>{const w=overlapFixture(ds(),ex,{mutate:entries=>entries.filter(e=>e.admission.body.admittedFrom!==45)});assert.equal(w.pins[1].status,'held');assert.equal(w.cuts[1].status,'held');});
test('backdated additional result prevents successor',()=>{const w=overlapFixture(ds(),ex,{mutate:(entries,{entry})=>[...entries,entry(ds()[2],{from:49})]});assert.equal(w.pins[1].status,'held');});
test('new receipt reusing an unsettled comparison unit cannot reserve another award',()=>{const d=ds();d[1].units=d[0].units;const w=overlapFixture(d,ex);assert.equal(w.cuts[1].reason,'global_reserved_effect_overlap');});
test('new work label cannot turn a reserved effect into a second award',()=>{const d=ds();const w=overlapFixture(d,ex);const c=prepareOverlapCut({expansionCutDigest:ex[1],pin:w.pins[1],descriptors:[{...d[0],workId:'expanded:'+h('another')},d[1]],reserved:w.reserved});assert.equal(c.status,'held');});
test('pin bytes and selected timestamp cannot be substituted',()=>{const d=ds(),w=overlapFixture(d,ex);const pin=structuredClone(w.pins[1]);pin.body.through=999;assert.equal(prepareOverlapCut({expansionCutDigest:ex[1],pin,descriptors:[d[1]],reserved:w.reserved}).status,'held');assert.equal(prepareOverlapCut({expansionCutDigest:ex[1],pin:w.pins[1],descriptors:[{...d[1],ordinal:48}],reserved:w.reserved}).status,'held');});
test('a selected effect cannot be silently omitted',()=>{const w=overlapFixture(ds(),ex);assert.equal(prepareOverlapCut({expansionCutDigest:ex[1],pin:w.pins[1],descriptors:[],reserved:w.reserved}).reason,'selected_effect_omitted');});
test('wrong retained previous pin holds a new verified snapshot',()=>{const w=overlapFixture(ds(),ex);assert.equal(pinPriority(w.next.input,w.next.config,{...w.opening,pinDigest:h('wrong')}).status,'held');});

test('cut-sized census still rejects the 129th opening entry',()=>{
 const d=ds(),w=overlapFixture(d,ex),other=Array.from({length:128},()=>JSON.parse(w.cuts[0].wire).entries[0]);
 assert.equal(prepareOverlapCut({expansionCutDigest:ex[0],pin:w.pins[0],descriptors:[d[0]],openingOtherEntries:other}).reason,'overlap_cut_input_invalid');
});
test('cut-sized census still rejects more than 2 MiB within the member bound',()=>{
 const d=ds(),w=overlapFixture(d,ex),base=JSON.parse(w.cuts[0].wire).entries[0];
 const full=Array.from({length:256},(_,i)=>h('oversized witness '+i)).sort();
 const others=Array.from({length:100},(_,i)=>({...base,workId:'mathematical:'+h('oversized work '+i),purposeId:'mathematical:verified-impact',valuationDigest:h('oversized value '+i),effectDigest:h('oversized effect '+i),units:[h('oversized unit '+i)],selection:{...base.selection,admissionDigests:full,verificationDigests:full}}));
 assert.ok(Buffer.byteLength(JSON.stringify(others))>2097152);
 const result=prepareOverlapCut({expansionCutDigest:ex[0],pin:w.pins[0],descriptors:[d[0]],openingOtherEntries:others});
 assert.equal(result.reason,'overlap_cut_invalid_or_over_budget');assert.equal(result.postingAuthorized,false);
});
