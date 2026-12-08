import assert from 'node:assert/strict';
import test from 'node:test';
import { readFileSync } from 'node:fs';
import { validateSnapshot, parseSelector, expansionCategoryIds } from '../lib/recognition/read-model.ts';
import policy from '../lib/recognition/automated/policy.json' with {type:'json'};
import seal from '../lib/recognition/automated/policy.seal.json' with {type:'json'};
const h=c=>c.repeat(64);
const now=Date.parse('2026-03-08T12:00:00Z');
const list=parseSelector(new URLSearchParams('limit=20'));
const names=JSON.parse(readFileSync(new URL('../lib/recognition/expansion/public-category-names.json',import.meta.url)));
function record(category='A02') {
  return {id:'expanded:'+h('a'),targetId:'fixture-interval-cover',title:names[category],summary:'Synthetic exact reconciled fixture.',category:{id:category,title:names[category]},capturedAt:'2026-03-08T11:59:00Z',status:'recognized',provenance:'synthetic',contributors:[{id:'github:101',handle:'fixture-verifier',role:'Synthetic beneficiary'},{id:'github:202',handle:'fixture-prover',role:'Synthetic beneficiary'}],evidence:[{id:'comparison',label:'Comparison',summary:'Synthetic verified outcome',url:null}],valuation:{amountMinor:300,band:'substantive',policyRevision:'fixture-expansion-0.1.0',policyDigest:h('b'),evidenceDigest:h('c'),resultDigest:h('d'),ruleId:'expansion-'+category.toLowerCase()+'-v1',allocations:[{contributorId:'github:101',amountMinor:150},{contributorId:'github:202',amountMinor:150}],explanation:[{label:'Verified units',detail:'Two fictional units.'}]},accounting:'disabled',earned:false};
}
function snapshot(r=record()) {return {schema:'lts.recognition.public.v3',mode:'recognition',cut:{epoch:3,generation:4,digest:h('e'),expiresAt:'2026-03-08T12:01:00Z'},records:[r],nextCursor:null,mathematicalPolicies:[{revision:'fixture-math-qualified-2',digest:h('f')}],expansionPolicies:[{revision:'fixture-expansion-0.1.0',digest:h('b')}]};}
for(const category of expansionCategoryIds)test(`${category}: native expanded record accepted`,()=>assert.ok(validateSnapshot(snapshot(record(category)),list,now)));
test('all 45 new categories are distinct from seven frozen categories',()=>{assert.equal(expansionCategoryIds.length,45);assert.equal(new Set(expansionCategoryIds).size,45);assert.equal(Object.keys(names).length,45);assert.ok(!['A01','A03','A04','A06','C02','C07','E02'].some(c=>expansionCategoryIds.includes(c)));});
const mutations=[
 ['earned',s=>s.records[0].earned=true], ['retained provenance',s=>s.records[0].provenance='retained'], ['category mismatch',s=>s.records[0].category.id='A05'],
 ['unknown category',s=>s.records[0].category.id='F99'], ['rule mismatch',s=>s.records[0].valuation.ruleId='expansion-a05-v1'], ['missing expansion policy',s=>delete s.expansionPolicies],
 ['wrong digest',s=>s.records[0].valuation.policyDigest=h('9')],['wrong revision',s=>s.records[0].valuation.policyRevision='wrong'], ['duplicate policy',s=>s.expansionPolicies.push(s.expansionPolicies[0])],
 ['frozen policy substitution',s=>s.expansionPolicies[0].digest=seal.artifactSha256], ['math policy alias',s=>s.expansionPolicies[0].digest=h('f')], ['invalid work',s=>s.records[0].id='fixture:unbound'],
 ['held numeric valuation',s=>s.records[0].status='held'], ['amount changed',s=>s.records[0].valuation.amountMinor=301], ['allocation changed',s=>s.records[0].valuation.allocations[0].amountMinor=151],
 ['allocation duplicate',s=>s.records[0].valuation.allocations[1].contributorId='github:101'], ['unknown beneficiary',s=>s.records[0].valuation.allocations[1].contributorId='github:999'],
 ['bad numeric actor',s=>s.records[0].contributors[0].id='github:001'], ['unsafe number',s=>s.records[0].valuation.amountMinor=Number.MAX_SAFE_INTEGER+1], ['expired',s=>s.cut.expiresAt='2026-03-08T12:00:00Z'],
 ['v2 cannot authorize expansion',s=>{delete s.expansionPolicies;s.schema='lts.recognition.public.v2'}], ['wrong scope',s=>s.records[0].id='expanded:'+h('0')],
];
for(const [name,mutate] of mutations)test(`reject ${name}`,()=>{const s=snapshot();mutate(s);const selector=name==='wrong scope'?parseSelector(new URLSearchParams({view:'work',id:record().id})):list;assert.equal(validateSnapshot(s,selector,now),null);});
test('exceptional arithmetic result and corrected record shape',()=>{const s=snapshot();const r=s.records[0];r.valuation.band='exceptional';r.valuation.amountMinor=2730;r.valuation.allocations.forEach(a=>a.amountMinor=1365);r.status='corrected';r.accounting='corrected';assert.ok(validateSnapshot(s,list,now));r.accounting='disabled';assert.equal(validateSnapshot(s,list,now),null);});
test('pending expansion is nonnumeric and explicit',()=>{const s=snapshot();const r=s.records[0];r.valuation=null;r.status='pending';r.accounting='unresolved';assert.ok(validateSnapshot(s,list,now));r.status='recognized';assert.equal(validateSnapshot(s,list,now),null);});
test('mixed v3 page accepts frozen E02 and mathematical records unchanged',()=>{const s=snapshot();const e=record();e.id='e02:'+h('1');e.category={id:'E02',title:'Efficiency'};e.valuation.ruleId=policy.rules.checkingEfficiency.id;e.valuation.policyRevision=policy.policyRevision;e.valuation.policyDigest=seal.artifactSha256;const m=record();m.id='mathematical:'+h('2');m.category={id:'A01',title:'Complete proof'};m.valuation.ruleId='mathematical-verified-units-v1';m.valuation.policyRevision=s.mathematicalPolicies[0].revision;m.valuation.policyDigest=h('f');s.records.push(e,m);assert.ok(validateSnapshot(s,list,now));});
test('legacy v1 and v2 still validate',()=>{const e=record();e.id='e02:'+h('1');e.category={id:'E02',title:'Efficiency'};e.valuation.ruleId=policy.rules.checkingEfficiency.id;e.valuation.policyRevision=policy.policyRevision;e.valuation.policyDigest=seal.artifactSha256;const s=snapshot(e);delete s.expansionPolicies;s.schema='lts.recognition.public.v2';assert.ok(validateSnapshot(s,list,now));delete s.mathematicalPolicies;s.schema='lts.recognition.public.v1';assert.ok(validateSnapshot(s,list,now));});
