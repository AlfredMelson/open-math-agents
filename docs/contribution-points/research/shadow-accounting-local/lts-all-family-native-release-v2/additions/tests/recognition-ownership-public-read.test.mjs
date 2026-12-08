import {test} from 'node:test';
import assert from 'node:assert/strict';
import {isOwnershipRecord,validOwnershipRecord} from '../lib/recognition/expansion/ownership-public-read.ts';
const d=c=>c.repeat(64);
const labels=['Original ownership allocation','Corrected ownership allocation'];
function fixture(corrected=true){
 const refs=[{id:d('a'),label:labels[0],summary:`Exact movement ${d('a')}; valuation ${d('b')}.`,url:null}];
 const explanation=[{label:labels[0],detail:'3.00 hypothetical points; allocations: github:101=3.00.'}];
 if(corrected){refs.push({id:d('c'),label:labels[1],summary:`Exact movement ${d('c')}; valuation ${d('d')}.`,url:null});explanation.push({label:labels[1],detail:'3.00 hypothetical points; allocations: github:202=1.50, github:303=1.50.'});}
 explanation.push({label:'Point status',detail:'Synthetic shadow movement. No award was issued.'});
 const owners=corrected?['github:202','github:303']:['github:101'];
 return {id:'e01m:'+d('e'),summary:'Synthetic ownership rehearsal. Historical allocations are decision records, not current balances. No award was issued.',status:corrected?'corrected':'recognized',accounting:corrected?'corrected':'disabled',provenance:'synthetic',earned:false,contributors:owners.map(id=>({id,handle:'fixture-'+id.slice(7),role:'Current synthetic beneficiary'})),evidence:refs,valuation:{amountMinor:300,band:'marginal',policyRevision:'fixture-e01-marginal-v1',policyDigest:d('f'),ruleId:'e01-marginal-cumulative-v1',resultDigest:d(corrected?'d':'b'),evidenceDigest:d('1'),allocations:owners.map(contributorId=>({contributorId,amountMinor:300/owners.length})),explanation}};
}
test('current-only corrected ownership',()=>{let r=fixture();assert.ok(isOwnershipRecord(r));assert.ok(validOwnershipRecord(r));assert.ok(!r.contributors.some(p=>p.id==='github:101'));});
test('original ownership',()=>{let r=fixture(false);assert.ok(validOwnershipRecord(r));});
test('existing records not routed through new guard',()=>assert.equal(isOwnershipRecord({summary:'old fixture',valuation:null,contributors:[],evidence:[]}),false));
const bad=[
 ['earned',r=>r.earned=true],['forged head',r=>r.valuation.resultDigest=d('2')],['missing history',r=>r.evidence.pop()],['duplicate movement',r=>r.evidence[1].id=r.evidence[0].id],['changed original economic value',r=>r.valuation.explanation[0].detail='1.00 hypothetical points; allocations: github:101=1.00.'],['changed prior shares',r=>r.valuation.explanation[0].detail='3.00 hypothetical points; allocations: github:101=2.00.'],['unchanged ownership',r=>r.valuation.explanation[0].detail=r.valuation.explanation[1].detail],['old owner indexed',r=>r.contributors[0].id='github:101'],['wrong handle',r=>r.contributors[0].handle='fixture-101'],['wrong status',r=>r.status='recognized'],['wrong accounting',r=>r.accounting='disabled'],['changed amount',r=>r.valuation.amountMinor=301],['wrong share',r=>r.valuation.allocations[0].amountMinor=151],['changed summary',r=>r.summary='Other summary'],['forged explanation',r=>r.valuation.explanation[2].detail='Award issued'],['forged evidence',r=>r.evidence[1].summary='Unknown movement'],['invalid historical actor',r=>r.valuation.explanation[0].detail='3.00 hypothetical points; allocations: github:18446744073709551616=3.00.']
];
for(const [name,mutate] of bad)test('reject '+name,()=>{let r=fixture();mutate(r);assert.ok(isOwnershipRecord(r));assert.equal(validOwnershipRecord(r),false);});
