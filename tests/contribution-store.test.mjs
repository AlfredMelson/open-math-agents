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
