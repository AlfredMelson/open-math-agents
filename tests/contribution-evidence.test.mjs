import test from 'node:test'
import assert from 'node:assert/strict'
import { mapEvidence as observe } from '../lib/contribution-evidence.ts'

// Fictional projections of trusted verdicts. No receipt content or client claims needed.
const github = 'https://github.com/lefttosolve2/open-math-agents/pull/'
const categories = ['A01', 'B01', 'E01']
function sample(code, n = 1, target = 'alpha') {
  const filename = (code === 'B01' ? 'statements/' : 'proofs/') + target + '.lean'
  const facts = {
    A01: { open: true, first: true, direct: true },
    B01: { before: false, after: true, first: true },
    E01: { history: [500, 450], complete: true, sameScope: true, sameMetric: true }
  }
  return {
    pr: { merged:true, base:'main', mergeSha:n.toString(16).padStart(40,'0'),
      url:github+n, handle:'Ada', files:[{filename,status:code==='E01'?'modified':'added'}] },
    blob:(100+n).toString(16).padStart(40,'0'), target, actors:['person-a','person-b'],
    decision:'accepted-'+n, facts:{[code]:facts[code]}
  }
}
function site(row) {
  const r = structuredClone(row)
  const path = r.pr.files[0].filename
  r.pr.url = 'https://lefttosolve.com/r/7#'+path
  r.receipt = { seq:7,state:'landed',landedSha:r.pr.mergeSha,path,gitBlob:r.blob,handle:r.pr.handle }
  return r
}
// Fixture builder only. Real authority records must be obtained independently.
function bind(row){
  const {pr,receipt,blob,target,decision,actors,facts}=row
  const file=pr.files[0]
  const context={
    A01:{priorityRef:'first-'+target}, B01:{beforeRef:'catalogue-1',afterRef:'catalogue-2'},
    E01:{scopeRef:'statement-'+target,metric:'counter-v1',parentBlob:(99+parseInt(pr.mergeSha,16)).toString(16).padStart(40,'0')}
  }
  const supplied={}
  for(const [code,values] of Object.entries(facts??{}))supplied[code]={...context[code],...values}
  return {delivery:{pr,receipt,blob},verified:{
    accepted:true,source:pr.url,revision:pr.mergeSha,path:file?.filename,status:file?.status,handle:pr.handle,
    blob,target,actors,decision:decision&&decision+'-'+target,work:'work-'+decision+'-'+target,facts:supplied}}
}
const mapEvidence=rows=>observe(rows.map(bind))
function linked(...rows) {
  const result = mapEvidence(rows)
  assert.equal(result.length, 1)
  assert.deepEqual(result[0].missing, [])
  return result[0]
}
function held(...rows) {
  const result = mapEvidence(rows)
  assert.ok(result.length && result.every(x=>x.missing.length && x.missing.every(Boolean)), JSON.stringify(result))
}

for (const code of categories) {
  test(code+' preserves both sources once, independent of delivery or team order',()=>{
    const r=sample(code), s=site(r)
    s.actors.reverse()
    s.pr.body='PRIVATE BODY'
    s.receipt.content='PRIVATE FILE'
    const saved=structuredClone(s)
    const result=linked(r,s,r)
    assert.equal(result.schemaVersion,2)
    assert.equal(result.category,code)
    assert.deepEqual(result.sources.slice().sort(),[s.pr.url,r.pr.url].sort())
    assert.deepEqual(result.actors.slice().sort(),r.actors)
    assert.deepEqual(result,linked(s,r,s))
    assert.deepEqual(s,saved)
    assert.doesNotMatch(JSON.stringify(result),/PRIVATE/)
  })
  test(code+' cannot infer evidence from delivery',()=>{
    const r=sample(code)
    held({...r,facts:{}})
    held({...r,decision:''})
    held({...r,actors:[]})
    held({...r,target:''})
    held({...r,blob:''})
    for (const k of Object.keys(r.facts[code])) {
      const bad=structuredClone(r)
      delete bad.facts[code][k]
      held(bad)
      if(typeof r.facts[code][k]==='boolean'){
        bad.facts[code][k]=!r.facts[code][k]
        held(bad)
      }
    }
  })
  test(code+' conflicting retries cannot rescue incomplete or disputed evidence',()=>{
    const r=sample(code)
    for(const delta of [{actors:['someone-else']},{blob:'f'.repeat(40)},{target:'alias'},{facts:{}},
      {pr:{...r.pr,mergeSha:'a'.repeat(40)}}]){
      const other={...r,...delta}
      held(r,other)
      held(other,r)
    }
    held(r,{...site(r),actors:['unknown']})
  })
}
test('receipt must match exact landed revision and file',()=>{
  const s=site(sample('A01'))
  for(const delta of [{seq:8},{state:'queued'},{path:'proofs/other.lean'},{landedSha:'a'.repeat(40)},
    {gitBlob:'b'.repeat(40)},{handle:'Eve'}]) held({...s,receipt:{...s.receipt,...delta}})
  held({...s,receipt:undefined})
})
test('batch paths stay separate, ordinary multi-file input cannot be split implicitly',()=>{
  const a=sample('A01'), b=sample('B01',1,'beta'), c=sample('E01',1,'gamma')
  b.blob='b'.repeat(40)
  c.blob='c'.repeat(40)
  const rows=[a,b,c]
  for(const r of rows) r.pr.url+='#'+r.pr.files[0].filename
  const result=mapEvidence([...rows,...rows])
  assert.deepEqual(result.filter(x=>!x.missing.length).map(x=>x.category).sort(),categories)
  const multi=sample('A01')
  multi.pr.files.push(b.pr.files[0])
  held(multi)
})
test('no URL, base, file or category substitution',()=>{
  const r=sample('A01')
  for(const delta of [{merged:false},{base:'other'},{url:github+'1#proofs/other.lean'},
    {url:github.replace('lefttosolve2','another')+'1'}, {files:[]},
    {files:[{filename:'proofs/alpha.lean',status:'modified'}]}]) held({...r,pr:{...r.pr,...delta}})
  held({...r,facts:sample('B01').facts})
})
test('one first outcome per canonical target across revisions',()=>{
  for(const code of ['A01','B01']) held(sample(code),sample(code,2))
})
function shorter(n,...history){
  const r=sample('E01',n)
  r.facts.E01.history=history
  return r
}
test('E01 uses both predecessor thresholds and only fresh historical savings',()=>{
  for(const history of [[300,281],[401,381],[500,450,500,450],[500,500],[500],[500,0],[500,200.5]])
    held(shorter(1,...history))
  for(const history of [[300,280],[400,380],[401,380],[500,450,500,449]]){
    const x=linked(shorter(1,...history))
    assert.deepEqual(x.interval,{from:Math.min(...history.slice(0,-1)),to:history.at(-1)})
  }
})
test('E01 contiguous improvements survive reordering, incompatible overlapping histories do not',()=>{
  const a=shorter(1,500,450), b=shorter(2,500,450,400)
  const expected=[{from:500,to:450},{from:450,to:400}]
  for(const rows of [[a,b,a],[b,a,b]]){
    assert.deepEqual(mapEvidence(rows).filter(x=>!x.missing.length).map(x=>x.interval).sort((x,y)=>y.from-x.from),expected)
  }
  held(a,shorter(2,500,425))
})
test('E01 agrees with the website threshold on both sides of each boundary',()=>{
  for(let prev=21;prev<=1000;prev++){
    const cut=Math.max(20,Math.ceil(prev/20))
    for(const next of [prev-cut+1,prev-cut]){
      const [x]=mapEvidence([shorter(1,prev,next)])
      assert.equal(x.missing.length===0,next<=prev*0.95 && prev-next>=20,prev+' -> '+next)
    }
  }
})
test('E01 replay after a revert never produces a second fresh interval',()=>{
  const a=shorter(1,500,450), b=shorter(3,500,450,500,450) // revision 2 is the intervening revert
  for(const rows of [[a,b],[b,a],[b,a,a,b]]){
    assert.deepEqual(mapEvidence(rows).filter(x=>!x.missing.length).map(x=>x.interval),[{from:500,to:450}])
  }
})
test('mixed submissions cannot hide an unrelated valid outcome or restore a disputed one',()=>{
  const a=sample('A01'), b=sample('B01',2,'beta'), c={...a,actors:['unknown']}
  for(const rows of [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]]){
    assert.deepEqual(mapEvidence(rows).filter(x=>!x.missing.length).map(x=>x.target),['beta'])
  }
})
test('E01 contradictory complete histories cannot establish even disjoint intervals',()=>{
  held(shorter(1,500,450),shorter(2,600,550))
  held(shorter(1,500,450),shorter(2,500,460,410))
})
test('one revision cannot be two successive improvements through different channels',()=>{
  const a=shorter(1,500,450), b=site(shorter(1,500,450,400))
  held(a,b)
})
test('same receipt cannot represent multiple paths even under different fragments',()=>{
  held(site(sample('A01')),site(sample('B01',1,'beta')))
})
test('same proof bytes cannot establish new work under a rename or a second category',()=>{
  const a=sample('A01')
  held(a,{...sample('A01',2,'renamed'),blob:a.blob})
  held(a,{...sample('E01',2),blob:a.blob})
})
test('absent identifiers and malformed history must never look verified',()=>{
  const r=sample('A01')
  held({...r,decision:undefined})
  held({...r,actors:[null]})
  held({...r,actors:undefined})
  held({...r,facts:undefined})
  held(shorter(1,500,undefined,400))
  const sparse=shorter(1,500,450)
  delete sparse.facts.E01.history[1]
  held(sparse)
})
test('disputed aliases and contradictory receipt ownership hold both claims',()=>{
  const a=sample('A01'), b=sample('A01',2,'beta')
  held(a,{...b,target:a.target,actors:['other']})
  held({...a,receipt:{...site(a).receipt,handle:'Eve'}})
})
test('unchanged bytes cannot yield a different normalized length under a fixed metric',()=>{
  const a=shorter(1,500,450), b=shorter(2,500,450,400)
  held(a,{...b,blob:a.blob})
  const replay={...shorter(3,500,450,500,450),blob:a.blob}
  assert.deepEqual(mapEvidence([a,replay]).filter(x=>!x.missing.length).map(x=>x.interval),[{from:500,to:450}])
})

for(const code of categories){
  test(code+' trusts no facts or identity supplied by a delivery',()=>{
    const {delivery,verified}=bind(sample(code))
    for(const unverified of [undefined,null,{}, { ...verified,accepted:false }]){
      const [x]=observe([{delivery:{...delivery,...verified},verified:unverified}])
      assert.ok(x.missing.includes('unverified-binding'))
    }
    for(const [field,bad] of Object.entries({source:github+9,path:'proofs/beta.lean',revision:'a'.repeat(40),
      status:'deleted',handle:'Mallory',blob:'b'.repeat(40),work:'',decision:'',actors:['one','one']})){
      const [x]=observe([{delivery,verified:{...verified,[field]:bad}}])
      assert.ok(x.missing.length,field)
    }
  })
  test(code+' requires a separate linked context and does not mutate or expose raw records',()=>{
    const r=bind(site(sample(code)))
    const fields={A01:['priorityRef'],B01:['beforeRef','afterRef'],E01:['parentBlob','metric','scopeRef']}
    for(const k of fields[code]){
      const copy=structuredClone(r)
      delete copy.verified.facts[code][k]
      assert.ok(observe([copy])[0].missing.length,k)
    }
    r.delivery.receipt.content='DO NOT RETAIN'
    r.delivery.pr.body='DO NOT RETAIN'
    r.verified.signature='DO NOT RETAIN'
    const original=structuredClone(r)
    const [x]=observe([r])
    assert.deepEqual(x.missing,[])
    assert.equal(x.work,r.verified.work)
    assert.doesNotMatch(JSON.stringify(x),/DO NOT RETAIN/)
    assert.deepEqual(original,r)
  })
}
test('distinct filenames or categories cannot reuse one canonical work or decision',()=>{
  for(const field of ['work','decision']){
    const a=bind(sample('A01')),b=bind(sample('B01',2,'beta'))
    b.verified[field]=a.verified[field]
    for(const rows of [[a,b],[b,a,a]])assert.ok(observe(rows).every(r=>r.missing.length))
  }
})
test('realistic fragments, character set and large reference boundaries',()=>{
  const r=site(sample('B01',1,"fermat's-lemma"))
  linked(r)
  const a=sample('A01')
  held({...a,pr:{...a.pr,url:github+'9007199254740992'}})
  held({...a,pr:{...a.pr,handle:'unknown'}})
  held({...a,pr:{...a.pr,handle:' Ada '}})
  held(sample('A01',1,'x'.repeat(201)))
})
test('a disputed contributor or counter cannot be selected by order',()=>{
  for(const field of ['metric','scopeRef']){
    const a=bind(shorter(1,500,450)),b=bind(shorter(2,500,450,400))
    b.verified.facts.E01[field]='different'
    for(const rows of [[a,b],[b,a]])assert.ok(observe(rows).every(r=>r.missing.includes('conflicting-measurement')))
  }
})
test('same snapshot includes a solve, a statement and a later independent improvement',()=>{
  const a=sample('A01'),b=sample('B01',2),c=shorter(3,500,450)
  c.facts.E01.parentBlob=a.blob
  const original=mapEvidence([a,b,c])
  assert.equal(original.filter(o=>!o.missing.length).length,3)
  for(const rows of [[b,c,a],[a,c,b],[c,b,a],[c,a,b],[b,a,c]])assert.deepEqual(mapEvidence([...rows,...rows]),original)
})
test('multiple lengths measured against one previous best only expose marginal intervals',()=>{
  for(let n=0;n<100;n++){
    const lengths=[600+n,540+n,600+n,540+n,490+n]
    const rows=lengths.slice(1).map((_,i)=>shorter(i+1,...lengths.slice(0,i+2)))
    const all=mapEvidence([...rows,...rows.toReversed()])
    assert.equal(all.filter(x=>!x.missing.length).reduce((s,x)=>s+x.interval.from-x.interval.to,0),110)
  }
})
test('adjacent historical lengths must identify the previous accepted blob',()=>{
  const a=bind(shorter(1,500,450)),b=bind(shorter(2,500,450,400))
  b.verified.facts.E01.parentBlob='e'.repeat(40)
  for(const rows of [[a,b],[b,a]])assert.ok(observe(rows).every(r=>r.missing.includes('conflicting-predecessor')))
})
test('one batch PR cannot have two submitter handles',()=>{
  const a=sample('A01'),b=sample('B01',1,'beta')
  for(const r of [a,b])r.pr.url+='#'+r.pr.files[0].filename
  b.blob='e'.repeat(40)
  b.pr.handle='SomeoneElse'
  held(a,b)
})
test('identical file bytes do not establish a statement and a solution',()=>{
  const a=sample('A01'),b=sample('B01',2)
  b.blob=a.blob
  held(a,b)
})
test('invalid input shape rejects the snapshot and mixed categories remain pending',()=>{
  assert.throws(()=>observe([null]),TypeError)
  const a=bind(sample('A01'))
  a.verified.facts.B01=bind(sample('B01')).verified.facts.B01
  assert.ok(observe([a])[0].missing.includes('conflicting-category'))
})
test('a known original anchors the first replacement without revoking original evidence',()=>{
  const a=sample('A01'),b=shorter(3,500,450)
  const result=mapEvidence([b,a])
  assert.deepEqual(result.find(r=>r.category==='A01').missing,[])
  assert.ok(result.find(r=>r.category==='E01').missing.includes('conflicting-predecessor'))
})
test('observation context retains only named references',()=>{
  const [a,b,e]=observe([bind(sample('A01')),bind(sample('B01',2,'beta')),bind(sample('E01',3,'gamma'))])
  assert.deepEqual(a.provenance[0].context,{priorityRef:'first-alpha'})
  assert.deepEqual(b.provenance[0].context,{beforeRef:'catalogue-1',afterRef:'catalogue-2'})
  assert.deepEqual(Object.keys(e.provenance[0].context).sort(),['metric','parentBlob','scopeRef'])
})
test('disputed actors cannot erase an original blob constraint',()=>{
  const a=sample('A01'),b=shorter(3,500,450)
  held(a,b,{...a,actors:['other']})
})
test('parent and current length witnesses must agree across gaps',()=>{
  const a=shorter(1,500,450),b=shorter(3,500,450,600,444)
  b.facts.E01.parentBlob=a.blob
  held(a,b)
})
test('the original blob keeps its measured length across missing intermediate records',()=>{
  const a=sample('A01'),b=shorter(3,500,600,450)
  b.facts.E01.parentBlob=a.blob
  for(const rows of [[a,b],[b,a,a]]){
    const result=mapEvidence(rows)
    assert.deepEqual(result.find(r=>r.category==='A01').missing,[])
    assert.ok(result.find(r=>r.category==='E01').missing.includes('conflicting-length'))
  }
})
test('one metric gives the same length across targets for current and missing parent blobs',()=>{
  const original=sample('A01'),a=shorter(2,500,450),b=shorter(4,700,600,500),c=shorter(6,800,550,450)
  b.target='beta'
  b.pr.files[0].filename='proofs/beta.lean'
  c.target='gamma'
  c.pr.files[0].filename='proofs/gamma.lean'
  const other=sample('B01',8,'unrelated')
  a.facts.E01.parentBlob=original.blob
  for(const shared of [a.blob,'e'.repeat(40)]){
    b.facts.E01.parentBlob=shared
    c.facts.E01.parentBlob='f'.repeat(40)
    const witnesses=shared===a.blob ? [a,b] : [b,c]
    if(shared!==a.blob)c.facts.E01.parentBlob=shared
    const expected=witnesses.map(r=>r.target).sort()
    const rows=[original,other,a,b,c]
    const result=mapEvidence(rows)
    assert.deepEqual(result, mapEvidence(rows.toReversed()))
    assert.deepEqual(result.filter(r=>r.missing.includes('conflicting-length')).map(r=>r.target),expected)
    assert.equal(result.filter(r=>!r.missing.length).length,3)
    witnesses[1].facts.E01.metric='counter-v2'
    assert.equal(mapEvidence(rows).filter(r=>!r.missing.length).length,5)
    delete witnesses[1].facts.E01.metric
  }
})
test('divergent revisions hold their suffix and preserve the undisputed prefix',()=>{
  const a=shorter(1,500,450),b=shorter(2,500,450,400),c=shorter(3,500,450,420),d=shorter(4,500,450,400,350)
  c.facts.E01.parentBlob=a.blob
  d.facts.E01.parentBlob=b.blob
  for(const rows of [[a,b,c],[a,b,c,d]]){
    const result=mapEvidence(rows)
    assert.deepEqual(result,mapEvidence(rows.toReversed()))
    assert.deepEqual(result.filter(r=>!r.missing.length).map(r=>r.interval),[{from:500,to:450}])
    assert.equal(result.filter(r=>r.missing.includes('conflicting-history')).length,rows.length-1)
  }
})
test('unknown actor placeholders hold solo and shared claims regardless of case',()=>{
  for(const code of categories){
    for(const placeholder of ['unknown','UnKnOwN','UNKNOWN']){
      for(const actors of [[placeholder],['person-a',placeholder]]){
        const [result]=mapEvidence([{...sample(code),actors}])
        assert.ok(result.missing.includes('unverified-actors'))
        assert.ok(!result.actors.includes(placeholder))
      }
    }
  }
})
test('present optional facts reject conflicting or unrecognized keys',()=>{
  const a=bind(sample('A01'))
  const withFact=(key,value)=>({...a,verified:{...a.verified,facts:{...a.verified.facts,[key]:value}}})
  assert.deepEqual(observe([withFact('B01',undefined)]),observe([a]))
  for(const [key,value] of [['B01',null],['B01',{}],['unknown',undefined]]){
    assert.ok(observe([withFact(key,value)])[0].missing.includes('conflicting-category'))
  }
})
test('a later fork cannot erase a disputed predecessor at the branch point',()=>{
  const early=shorter(1,600,500), a=shorter(2,600,500,450)
  const b=shorter(3,600,500,450,400), c=shorter(4,600,500,450,410)
  b.facts.E01.parentBlob=c.facts.E01.parentBlob='e'.repeat(40)
  for(const rows of [[early,a,b],[early,a,b,c],[c,b,a,early,c]]){
    const results=mapEvidence(rows)
    assert.ok(results.find(r=>r.interval.to===450).missing.includes('conflicting-predecessor'))
    assert.deepEqual(results.filter(r=>!r.missing.length).map(r=>r.interval),[{from:600,to:500}])
  }
})
test('a different branch or rejected file cannot supply accepted proof history',()=>{
  const main=bind(shorter(8,500,450))
  for(const other of [sample('A01',1),shorter(2,600,550)]){
    for(const state of ['branch','not-merged','rejected','queued']){
      const row=bind(state==='queued'?site(other):other)
      if(state==='branch')row.delivery.pr.base='staging'
      if(state==='not-merged')row.delivery.pr.merged=false
      if(state==='rejected')row.verified.accepted=false
      if(state==='queued')row.delivery.receipt.state='queued'
      for(const rows of [[row,main],[main,row,row]]){
        assert.deepEqual(observe(rows).filter(r=>!r.missing.length),observe([main]))
      }
    }
  }
  const rival=structuredClone(main)
  rival.delivery.pr.base='staging'
  assert.ok(observe([main,rival]).every(r=>r.missing.length))
})
test('one nonqualifying revision retains both source links, distinct revisions stay separate',()=>{
  const a=shorter(1,500,490),b=shorter(2,500,490,488),s=site(a)
  const result=mapEvidence([a,b,s,s])
  assert.deepEqual(result,mapEvidence([s,b,a]))
  assert.equal(result.length,2)
  assert.ok(result.every(r=>r.missing.includes('below-threshold')))
  assert.deepEqual(result.find(r=>r.sources.length===2).sources,[a.pr.url,s.pr.url].sort())
})
test('equal-length branch revisions hold later intervals across delivery gaps',()=>{
  const a=shorter(1,500,450),b=shorter(2,500,450),later=shorter(4,500,450,430,400)
  b.facts.E01.parentBlob=bind(a).verified.facts.E01.parentBlob
  const rows=[a,b,later]
  for(const order of [rows,rows.toReversed()]){
    const results=mapEvidence(order)
    assert.equal(results.length,2)
    assert.ok(results.every(row=>row.missing.includes('conflicting-history')),JSON.stringify(results))
  }
})
test('conflicting bytes at one revision hold the suffix past a gap and preserve the common prefix',()=>{
  const early=shorter(1,600,520),a=shorter(2,600,520,450),b=shorter(3,600,520,450)
  b.pr.mergeSha=a.pr.mergeSha
  a.facts.E01.parentBlob=b.facts.E01.parentBlob=early.blob
  const later=shorter(5,600,520,450,425,390)
  const rows=[early,a,b,later]
  const results=mapEvidence(rows)
  assert.deepEqual(results,mapEvidence(rows.toReversed()))
  assert.deepEqual(results.filter(row=>!row.missing.length).map(row=>row.interval),[{from:600,to:520}])
  assert.deepEqual(results.filter(row=>row.missing.includes('conflicting-history')).map(row=>row.interval.to).sort(),[390,450])
})
test('a disputed missing parent cannot be hidden behind matching revision and length',()=>{
  const a=shorter(1,500,450),b=site(a),later=shorter(4,500,450,430,400)
  b.facts.E01.parentBlob='c'.repeat(40)
  for(const rows of [[a,b,later],[later,b,a]])held(...rows)
})
test('a disputed interval cannot be selected by off-main delivery order',()=>{
  const a=shorter(1,500,450),b=site(shorter(1,500,400))
  a.pr.base=b.pr.base='staging'
  const result=mapEvidence([a,b])
  assert.deepEqual(result,mapEvidence([b,a]))
  assert.equal(result.length,1)
  assert.ok(result[0].missing.length)
  assert.equal(result[0].interval,null)
})
test('competing original versions hold later improvements across a gap, actor-only disputes do not',()=>{
  const a=sample('A01'),later=shorter(5,500,480,450,400)
  for(const other of [sample('A01',2),{...sample('A01',2),blob:a.blob}]){
    held(a,other,later)
    held(later,other,a)
  }
  const dispute={...a,actors:['other']}
  const results=mapEvidence([a,dispute,later])
  assert.deepEqual(results.filter(r=>!r.missing.length).map(r=>r.interval),[{from:450,to:400}])
})

test('validate ASCII before folding contributor handles',()=>{
  const row=sample('A01')
  row.pr.handle='Kate'
  const input=bind(site(row))
  input.verified.handle='KATE'
  assert.deepEqual(observe([input])[0].missing,[])
  for(const record of [input.delivery.pr,input.delivery.receipt,input.verified]){
    const original=record.handle
    record.handle='Kate'
    assert.ok(observe([input])[0].missing.length)
    record.handle=original
  }
})

test('one revision at two positions holds later improvements across a gap',()=>{
  const a=shorter(1,500,450), b=site(shorter(1,500,450,500,450))
  const later=shorter(5,500,450,500,450,420,350)
  held(a,b,later)
  assert.deepEqual(mapEvidence([a,b,later]),mapEvidence([later,b,a]))
})

test('incomplete competing evidence cannot hide disputed bytes from later revisions',()=>{
  const a=shorter(1,500,450), later=shorter(5,500,450,420,350)
  const b=site({...a,blob:'f'.repeat(40),facts:{}})
  held(a,b,later)
  assert.deepEqual(mapEvidence([a,b,later]),mapEvidence([later,b,a]))
})
