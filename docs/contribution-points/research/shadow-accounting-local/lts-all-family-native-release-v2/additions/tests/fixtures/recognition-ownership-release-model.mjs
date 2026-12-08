import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
import {parseSelector,validateSnapshot} from '../../lib/recognition/read-model.ts';
const data=JSON.parse(readFileSync(process.argv[2],'utf8'));
let records=0;
for(const {query,payload} of data){
 const selector=parseSelector(new URLSearchParams(query));assert.ok(selector,query);
 const validated=validateSnapshot(payload,selector,Date.now());assert.ok(validated,'native model rejected '+query+' '+JSON.stringify(payload.records.map(r=>[r.id,r.status])));records+=validated.records.length;
}
console.log(JSON.stringify({queries:data.length,records,earned:false}));
