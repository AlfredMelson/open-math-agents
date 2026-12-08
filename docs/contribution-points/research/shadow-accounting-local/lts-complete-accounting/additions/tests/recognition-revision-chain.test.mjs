import assert from 'node:assert/strict';
import test from 'node:test';
import { revisionSeries } from './fixtures/recognition-revision-chain.mjs';
import { hash, sha256 } from '../lib/recognition/expansion/wire.mjs';
const held=r=>{assert.equal(r.status,'held',JSON.stringify(r));assert.equal(r.postingAuthorized,false);};
test('durable original, decrease, ownership correction, restoration and terminal reversal',()=>{
 const f=revisionSeries(),rs=[f.advance({count:2}),f.advance({count:2,beneficiaries:['github:101']}),f.advance({count:3,beneficiaries:['github:101']}),f.advance({reverse:true})];
 assert.deepEqual([f.original.amountMinor,...rs.map(r=>JSON.parse(r.payload).amountMinor)],[1000,300,300,1000,0]);
 for(const r of rs){const v=JSON.parse(r.payload);assert.equal(r.digest,sha256(r.wire));assert.equal(r.valuationDigest,sha256(r.payload));assert.equal(r.accountingDigest,hash(['lts.expansion.revision-accounting.v1',r.digest,r.valuationDigest]));assert.deepEqual(v.newUnits,f.original.newUnits);assert.equal(v.policyDigest,f.original.policyDigest);assert.equal(v.allocations.reduce((n,a)=>n+a.minor,0),v.amountMinor);assert.equal(r.earned,false);assert.equal(r.postingAuthorized,false);}
 assert.deepEqual(JSON.parse(rs[1].payload).allocations.map(x=>[x.beneficiaryId,x.minor]),[['github:101',300]]);
 assert.equal(JSON.parse(rs[3].payload).band,'reversed');held(f.build({count:2}));
});
test('an increase beyond original verified units cannot be relabelled as correction',()=>held(revisionSeries().build({count:4})));
test('a no-op is held even when a new signed decision is presented',()=>held(revisionSeries().build({count:3})));
test('signed but changed original artifact reference is rejected',()=>held(revisionSeries().build({patchDecision:{originalArtifactDigest:'a'.repeat(64)}})));
test('signed but changed admission ordinal is rejected',()=>held(revisionSeries().build({patchDecision:{eventOrdinal:41}})));
test('stale previous valuation digest is rejected',()=>held(revisionSeries().build({patchHead:{previousValuationDigest:'b'.repeat(64)}})));
test('a different original custody cut is rejected',()=>held(revisionSeries().build({patchHead:{sourceCutDigest:'b'.repeat(64)}})));
test('an invalidity witness for another artifact cannot reverse a pool',()=>held(revisionSeries().build({reverse:true,invalidationPatch:{artifactDigest:'c'.repeat(64)}})));
test('unverified invalidity cannot reverse an original',()=>held(revisionSeries().build({reverse:true,invalidationPatch:{conclusion:'unresolved'}})));
test('tampered predecessor allocations cannot be used to calculate a revision',()=>{const f=revisionSeries(),v=structuredClone(f.original);v.allocations[0].minor++;held(f.build({currentOverride:v}));});
