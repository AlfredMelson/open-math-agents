import test from 'node:test'
import assert from 'node:assert/strict'
import {DatabaseSync} from 'node:sqlite'
import {mapEvidence} from '../lib/contribution-evidence.ts'
import {appendEvidence,readEvidence,EVIDENCE_SCHEMA} from '../lib/contribution-store.ts'
import {D1SubmitStore} from '../lib/submitstore.ts'

function setup(t){
  const db=new DatabaseSync(':memory:')
  t.after(()=>db.close())
  const prepare=(sql,args=[])=>({
    bind:(...values)=>prepare(sql,values),
    first:async()=>db.prepare(sql).get(...args)??null,
    all:async()=>({results:db.prepare(sql).all(...args)}),
    run:async()=>db.prepare(sql).run(...args),
    execute:()=>db.prepare(sql).run(...args),
  })
  const store={prepare,async batch(stmts){
    db.exec('BEGIN')
    try{
      const out=stmts.map(stmt=>stmt.execute())
      db.exec('COMMIT')
      return out
    }catch(error){db.exec('ROLLBACK');throw error}
  }}
  return {db,store}
}
function example(n=1){
  const target='example'+n,path='proofs/'+target+'.lean'
  const source='https://github.com/lefttosolve2/open-math-agents/pull/'+n
  const revision='a'.repeat(40),blob=n.toString(16).padStart(40,'0'),handle='Alice'
  const pr={url:source,handle,merged:true,base:'main',mergeSha:revision,files:[{filename:path,status:'added'}]}
  return {delivery:{pr,blob},verified:{source,revision,path,blob,handle,status:'added',target,accepted:true,
    actors:['person-a','person-b'],decision:'decision-'+n,work:'solve-'+n,
    facts:{A01:{priorityRef:'first-'+n,open:true,direct:true,first:true}}}}
}
test('table is opt-in and does not change submission initialization',async t=>{
  const {db,store}=setup(t)
  const submissions=new D1SubmitStore(store)
  await submissions.init()
  await assert.rejects(appendEvidence(store,[example()]),/no such table/)
  const tables=()=>db.prepare("SELECT name FROM sqlite_master WHERE type='table' ORDER BY name").all().map(r=>r.name)
  const before=tables()
  db.exec(EVIDENCE_SCHEMA)
  db.exec(EVIDENCE_SCHEMA)
  assert.deepEqual(tables().filter(x=>!before.includes(x)),['sub_evidence_v2'])
})
test('retries preserve one observation and exclude unrelated submitted text',async t=>{
  const {db,store}=setup(t)
  db.exec(EVIDENCE_SCHEMA)
  const a=example()
  const keys=await appendEvidence(store,[a])
  a.delivery.pr.body='PRIVATE'
  a.verified.actors.reverse()
  a.verified.facts.A01.note='PRIVATE'
  assert.deepEqual(await appendEvidence(store,[a]),keys)
  assert.doesNotMatch(db.prepare('SELECT body FROM sub_evidence_v2').get().body,/PRIVATE/)
  assert.deepEqual(mapEvidence(await readEvidence(store,keys)),mapEvidence([example()]))
})
test('a later binding can complete an exact receipt, a rival binding holds it',async t=>{
  const {db,store}=setup(t)
  db.exec(EVIDENCE_SCHEMA)
  const a=example()
  const keys=await appendEvidence(store,[{delivery:a.delivery}])
  assert.ok(mapEvidence(await readEvidence(store,keys))[0].missing.length)
  keys.push(...await appendEvidence(store,[a]))
  assert.deepEqual(mapEvidence(await readEvidence(store,keys))[0].missing,[])
  a.verified.actors=['other']
  keys.push(...await appendEvidence(store,[a]))
  assert.ok(mapEvidence(await readEvidence(store,keys))[0].missing.includes('actor-conflict'))
})
test('a partial or corrupt snapshot never silently clears',async t=>{
  const {db,store}=setup(t)
  db.exec(EVIDENCE_SCHEMA)
  const keys=await appendEvidence(store,[example(),example(2)])
  for(const bad of [[],keys.slice(1),[keys[0],keys[0]],['wrong',keys[1]]])
    await assert.rejects(readEvidence(store,bad))
  db.exec("UPDATE sub_evidence_v2 SET body='{}'")
  await assert.rejects(readEvidence(store,keys))
})
test('one failed insert rolls back the batch',async t=>{
  const {db,store}=setup(t)
  db.exec(EVIDENCE_SCHEMA)
  db.exec(`CREATE TRIGGER reject_second BEFORE INSERT ON sub_evidence_v2
    WHEN (SELECT count(*) FROM sub_evidence_v2)>0 BEGIN SELECT RAISE(ABORT,'interrupted'); END`)
  await assert.rejects(appendEvidence(store,[example(),example(2)]),/interrupted/)
  assert.deepEqual(await readEvidence(store,[]),[])
})
test('malformed contributor or file lists cannot become valid by projection',async t=>{
  const {db,store}=setup(t)
  db.exec(EVIDENCE_SCHEMA)
  const keys=await appendEvidence(store,[example()])
  for(const field of ['actors','files']){
    const bad=example(3)
    if(field==='actors') bad.verified.actors='abc'
    else bad.delivery.pr.files={0:bad.delivery.pr.files[0],length:1}
    await assert.rejects(appendEvidence(store,[example(2),bad]),/Expected/)
    assert.equal((await readEvidence(store,keys)).length,1)
  }
})
test('only null and absent bindings can be superseded by a later decision',async t=>{
  const {db,store}=setup(t)
  db.exec(EVIDENCE_SCHEMA)
  const a=example()
  const keys=await appendEvidence(store,[a])
  for(const bad of [false,0,'',[]]){
    await assert.rejects(appendEvidence(store,[{...a,verified:bad}]))
    await assert.rejects(appendEvidence(store,[{...a,delivery:{...a.delivery,receipt:bad}}]))
  }
  assert.deepEqual(mapEvidence(await readEvidence(store,keys)),mapEvidence([a]))
})
test('nested payloads cannot hitch a ride on projected fields',async t=>{
  const {db,store}=setup(t)
  db.exec(EVIDENCE_SCHEMA)
  const extra={body:'PRIVATE'}
  for(const inject of [
    a=>a.verified.facts.A01.priorityRef=extra,
    a=>a.verified.facts.A01.first=extra,
    a=>a.verified.actors=[extra],
    a=>a.verified.facts={E01:{history:[500,extra]}},
    a=>a.delivery.pr.files[0].filename=extra,
    a=>a.delivery.pr.url=extra,
    a=>a.delivery.receipt={handle:'alice',path:extra},
    a=>a.verified.work=extra
  ]){
    const bad=example(2)
    inject(bad)
    await assert.rejects(appendEvidence(store,[example(),bad]))
    assert.deepEqual(await readEvidence(store,[]),[])
  }
})
test('omitted optional facts and explicit disagreements survive a round trip consistently',async t=>{
  const {db,store}=setup(t)
  db.exec(EVIDENCE_SCHEMA)
  const a=example(), b=example(2)
  a.verified.facts.B01=undefined
  b.verified.facts.B01={beforeRef:'old',afterRef:'new'}
  const keys=await appendEvidence(store,[a,b])
  const result=mapEvidence(await readEvidence(store,keys))
  assert.deepEqual(result,mapEvidence([a,b]))
  assert.deepEqual(result[0].missing,[])
  assert.ok(result[1].missing.includes('conflicting-category'))
})
test('a pending v2 length does not block unrelated work on replay',async t=>{
  const {db,store}=setup(t)
  db.exec(EVIDENCE_SCHEMA)
  const good=example(), bad=example(2)
  bad.delivery.pr.files[0].status=bad.verified.status='modified'
  bad.verified.facts={E01:{parentBlob:'c'.repeat(40),scopeRef:'s',metric:'len',
    complete:true,sameScope:true,sameMetric:true,history:[500,450.5]}}
  const keys=await appendEvidence(store,[good,bad])
  bad.verified.facts.E01.history=[500,null]
  keys.push(...await appendEvidence(store,[bad]))
  const result=mapEvidence(await readEvidence(store,keys))
  assert.deepEqual(result.find(r=>r.category==='A01').missing,[])
  assert.ok(result.find(r=>r.category==='E01').missing.includes('missing-history'))
})
test('a retry in one batch issues one insert per distinct record and retains input order',async t=>{
  const {db,store}=setup(t)
  db.exec(EVIDENCE_SCHEMA)
  const retry=example()
  retry.verified.actors.reverse()
  const delivered=[]
  const tracked={...store,batch(stmts){delivered.push(stmts.length);return store.batch(stmts)}}
  const [a,b,c]=await appendEvidence(tracked,[example(),example(2),retry])
  assert.deepEqual(delivered,[2])
  assert.equal(a,c)
  assert.notEqual(a,b)
  assert.equal((await readEvidence(store,[a,b])).length,2)
})
test('storage cannot turn an invalid handle into a trusted ASCII identity',async t=>{
  const {db,store}=setup(t)
  db.exec(EVIDENCE_SCHEMA)
  const a=example()
  a.delivery.pr.handle='Kate'
  a.verified.handle='Kate'
  const keys=await appendEvidence(store,[a])
  const [stored]=await readEvidence(store,keys)
  assert.equal(stored.verified.handle,'Kate')
  assert.equal(stored.delivery.pr.handle,'kate')
  a.verified.handle=new String('Kate')
  await assert.rejects(appendEvidence(store,[a]),/handle/)
})
