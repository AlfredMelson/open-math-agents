// One event loop, 2,000 simultaneous authenticated operations waiting at one barrier.
// This checks ordering invariants under identical server timestamps, not throughput.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {mkdtempSync,readFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fixture} from './shield-fixture.mjs';
import {Store} from '../tools/shield/store.mjs';
import {handle} from '../tools/shield/service.mjs';
import {parseKeys} from '../lib/submitcore.ts';
import {requestText,seal,random,verifyReceipt} from '../tools/shield/protocol.mjs';

const dir=mkdtempSync(join(tmpdir(),'shield-stress-')), key=join(dir,'key');
const {catalog,config,target}=fixture();
const store=new Store(':memory:',config);
const clock=Date.now;
try {
  execFileSync('ssh-keygen',['-q','-t','ed25519','-N','','-C','synthetic','-f',key]);
  const keys=parseKeys(readFileSync(key+'.pub','utf8'));
  const time=clock();
  Date.now=()=>time;
  const batch=Array.from({length:1000},(_,i)=>seal(catalog,String(1+i%20),target,
    [{path:'proofs/mo-1.lean',content:'-- synthetic '+i}]));
  let waiting=0;
  const barrier=Promise.withResolvers();
  const timer=setTimeout(()=>barrier.reject(Error('incomplete barrier')),60000);
  const responses=await Promise.all([...batch,...batch].map(async data=>{
    const body={data,action:'submit',handle:'mock'+data.account,account:data.account,nonce:random(),time};
    body.signature=execFileSync('ssh-keygen',['-Y','sign','-q','-n','lefttosolve-shield','-f',key],
      {input:requestText(body),encoding:'utf8'});
    const response=await handle(new Request('https://fixture.invalid/api/shield',{method:'POST',body:JSON.stringify(body)}),
      store,async()=>{if(++waiting===2000) barrier.resolve(); await barrier.promise; return keys;});
    assert.equal(response.status,200);
    const {receipt}=await response.json();
    return verifyReceipt(receipt,catalog,config.root,data);
  }));
  clearTimeout(timer);
  assert.equal(waiting,2000);
  assert.deepEqual(responses.slice(0,1000),responses.slice(1000));
  assert.equal(new Set(responses.map(r=>r.seq)).size,1000);
  assert.equal(new Set(responses.map(r=>r.received)).size,1);
  assert.equal(store.head().seq,1000);
  console.log('PASS 2,000 pending authenticated requests, 1,000 exact retries, 1,000 receipts, one server timestamp');
} finally { Date.now=clock; store.db.close(); rmSync(dir,{recursive:true,force:true}); }
