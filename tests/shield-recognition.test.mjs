import {test} from 'node:test';
import assert from 'node:assert/strict';
import {fixture,pair} from './shield-fixture.mjs';
import {seal,signed,hash,random,digest} from '../tools/shield/protocol.mjs';
import {Store,scopeOf,ZERO,DAY} from '../tools/shield/store.mjs';
import {reconcile} from '../tools/shield/priority.mjs';
import {classifyHistory} from '../tools/shield/history.mjs';
import {appealStatus,protectedCensus,reviewCommitment,replayReview,rehearsal,writers} from '../tools/shield/recognition.mjs';

function example(t) {
  const f=fixture(),store=new Store(':memory:',f.config),scope=scopeOf(f.target);
  const canary='private fixture '+random();
  const e=seal(f.catalog,'101',f.target,[{path:'proofs/mo-1.lean',content:canary}]);
  const receipt=store.admit(e).receipt;
  store.finish(store.claim(),'verified',f.config.images[0]);
  const intake=pair(),appeal=pair(),custodian=pair();
  const keys=Object.fromEntries(writers.map(w=>[w,pair()]));
  const policy={intake:intake.public,appeal:appeal.public,custodian:custodian.public,repositoryId:12,
    writerKeys:Object.fromEntries(writers.map(w=>[w,keys[w].public])),
    uncertaintyMs:60_000,clockDomainDigest:random(),trust:new Map(),expectedScheduleDigest:random(),verificationContexts:[random()]};
  const now=receipt.received+61_000;
  const census=protectedCensus(store,scope,policy),row=census[0];
  const comparison=(overrides={},key=f.review.private)=>signed('comparison',{id:receipt.id,
    leaf:row.admission.revisionDigest,verification:row.verificationDigest,proof:random(),...overrides},key);
  policy.comparisons=[comparison()];
  const entry={admission:{body:row.admission},verdict:{body:{status:row.status,verificationDigest:row.verificationDigest}}};
  const frame=(entries=[entry])=>({asOf:now,cutDigest:random(),input:{cut:{body:{through:now}},entries}});
  const baseline=frame(),effect=random(),policyDigest=random();
  // Contract double only. The independently pinned resolver handles all
  // ordering, authority, membership and continuity in the integration run.
  const resolver={
    resolveSubmissionPriority(input,cfg) {
      assert.deepEqual(cfg.channels,['github-pr','registered-branch','shield','site-receipt']);
      return {scopeDigest:scope,status:'complete-priority-review',postingAuthorized:false,cutDigest:cfg.expectedCutDigest,
        decisions:[{effectDigest:effect,status:'priority-selected',postingAuthorized:false,
          selection:{...row.admission,policyDigest}}]};
    },
    reviewPriorityContinuity(){return {status:'unchanged'};}
  };
  const prepare=(history=[baseline],events=[])=>{
    const seal=signed('priority-seal',reviewCommitment(store,scope,history,events,policy,now),custodian.private);
    policy.current=hash('priority-seal',seal);
    return {history,events,seal};
  };
  const run=(data=prepare(),r=resolver,at=now)=>replayReview(store,scope,data,policy,r,at);
  const intent=(review,writer,overrides={},key=keys[writer].private)=>signed('writer-intent',
    {writer,effect,current:policy.current,identity:review.decisions[0].identity,...overrides},key);
  const event=(action,prev=ZERO,key=action==='file'?intake:appeal,evidence=random())=>
    signed('appeal',{prev,action,at:now,revision:row.admission.revisionDigest,evidence},key.private);
  t.after(()=>store.db.close());
  return {store,census,canary,receipt,policy,effect,prepare,run,baseline,frame,entry,resolver,now,event,intake,comparison,intent};
}

test('all delayed reviews have deadlines, only earlier unresolved obligations hold a protected ranking',()=>{
  const scope=random(), now=Date.now();
  const model=['verified','review','retry','checking','invalid','withdrawn'].map((state,i)=>({
    scope,received:now-DAY,seq:i+1,state,id:random()}));
  const result=reconcile(scope,model,[],null,now);
  assert.deepEqual(result.review.map(item=>item.id),model.slice(1,4).map(r=>r.id));
  assert.ok(result.review.every(item=>item.overdue && item.due===now));
  assert.equal(result.escalate.length,0);
  assert.equal(result.postingAuthorized,false);
  assert.throws(()=>reconcile(scope,[model[0],model[0]],[],null,now));
  assert.throws(()=>reconcile(scope,[model[0],{...model[1],received:0}],[],null,now));
});

test('open and overdue appeals hold recognition, separated roles, no clock-only forfeiture',t=>{
  const {census,policy,prepare,run,baseline,now,event,intake,store}=example(t);
  const file=event('file'),prev=hash('appeal-log',file);
  const recheck=event('request_recheck',prev,undefined,census[0].verificationDigest);
  const open=prepare([baseline],[file]);
  assert.equal(run(open).reason,'appeal');
  assert.equal(appealStatus(census,[file],policy,now+DAY-1).open[0].overdue,false);
  assert.equal(appealStatus(census,[file],policy,now+DAY).open[0].overdue,true);
  const released=prepare([baseline],[file,event('affirm',prev)]);
  assert.equal(run(released).status,'reviewed');
  assert.equal(run(open).status,'held','stale sealed appeal');
  assert.throws(()=>prepare([baseline],[file,event('affirm',prev,intake)]));
  assert.throws(()=>prepare([baseline],[file,file]));
  assert.throws(()=>prepare([baseline],[file,event('affirm')]));
  assert.throws(()=>prepare([baseline],[file,event('request_recheck',prev)]));
  assert.equal(run(prepare([baseline],[file,recheck])).reason,'appeal');
  assert.throws(()=>prepare([baseline],[file,recheck,event('affirm',hash('appeal-log',recheck))]));
  assert.equal(store.get('SELECT state FROM jobs').state,'verified');
});

test('custody, closed scope, evidence loss and verifier bindings gate every writer',t=>{
  const {policy,census,canary,entry,prepare,frame,run,baseline,resolver,now,store}=example(t);
  assert.ok(!JSON.stringify(census).includes(canary));
  assert.equal(census[0].admission.artifactDigest,digest(canary));
  const data=prepare();
  assert.equal(run(data).status,'reviewed');
  assert.equal(run(data,resolver,now+300001).status,'held');
  assert.equal(run({...data,history:[]}).status,'held');
  assert.equal(run(prepare([frame([])])).reason,'protected_coverage');
  const altered=structuredClone(entry);
  altered.verdict.body.verificationDigest=random();
  assert.equal(run(prepare([frame([altered])])).reason,'protected_coverage');
  const more=frame([entry,{admission:{body:{channel:'site-receipt'}},verdict:{body:{status:'unresolved'}}}]);
  assert.equal(run(prepare([more,baseline])).reason,'evidence_loss');
  const rollback={...resolver,reviewPriorityContinuity:()=>({status:'held'})};
  assert.equal(run(prepare([baseline,more]),rollback).reason,'correction_review');
  store.config.revoked.push(digest(policy.intake));
  assert.equal(run().status,'held');
  store.config.revoked.pop();
  store.run('INSERT INTO legacy_holds VALUES(?,?,?,?)',random(),'mo-1.R1.H2','{}',now);
  assert.equal(run().reason,'legacy_review');
});

test('independent source comparison is required for the exact opening and current check',t=>{
  const {store,policy,comparison,run,intent}=example(t);
  const sink=rehearsal(),review=run();
  t.after(()=>sink.close());
  const [stamp]=policy.comparisons;
  assert.equal(review.status,'reviewed');
  policy.comparisons=[comparison()];
  assert.throws(()=>sink.apply(review,policy.current,[intent(review,'team')]));
  for(const altered of [[],[stamp,stamp],[{...stamp,proof:random()}],[comparison({id:random()})],
    [comparison({leaf:random()})],[comparison({verification:random()})],[comparison({},pair().private)]]) {
    policy.comparisons=altered;
    assert.equal(run().status,'held');
  }
  policy.comparisons=[stamp];
  store.config.revoked.push(digest(store.config.review));
  assert.equal(run().status,'held');
  store.config.revoked.pop();
  assert.equal(run().status,'reviewed');
  store.config.worker={requireValidation:true};
  assert.throws(()=>protectedCensus(store,scopeOf(store.config.catalog.targets[0]),policy));
});

test('nine isolated writer projections share one immutable effect across retries and transaction rollback',t=>{
  const {run,effect,policy,store,receipt,intent}=example(t);
  const sink=rehearsal(),review=run();
  t.after(()=>sink.close());
  const batch=writers.map(writer=>intent(review,writer));
  const send=items=>sink.apply(review,policy.current,items);
  assert.throws(()=>send([...batch,{writer:'other',effect}]));
  for(const altered of [{writer:'team',effect},intent(review,'team',{identity:random()}),
    intent(review,'team',{current:random()}),intent(review,'team',{writer:'ledger'}),
    intent(review,'team',{},pair().private)]) assert.throws(()=>send([batch[0],altered]));
  assert.deepEqual(sink.counts(),{effects:0,acknowledgements:0});
  assert.throws(()=>sink.apply(structuredClone(review),policy.current,batch));
  assert.throws(()=>sink.apply(review,random(),batch));
  for(let i=0;i<100;i++) send(batch.reverse());
  assert.deepEqual(sink.counts(),{effects:1,acknowledgements:9});
  assert.equal(review.postingAuthorized,false);
  store.config.revoked.push(digest(policy.writerKeys.team));
  assert.throws(()=>send(batch),'a revoked writer invalidates the rehearsal');
  store.config.revoked.pop();
  policy.verificationContexts.push(random());
  assert.throws(()=>send(batch),'a changed authority invalidates the rehearsal');
  policy.verificationContexts.pop();
  store.config.revoked.push(digest(store.config.catalog.signing));
  assert.throws(()=>send(batch),'revoked signing authority');
  store.config.revoked.pop();
  store.withdraw(receipt.account,receipt.id);
  assert.throws(()=>send(batch),'a withdrawal invalidates even the latest prior projection');
});

test('historical observations retain exact members, partial evidence and inconsistent upper bounds',()=>{
  const r={source:'receipt',reference:random(),member:random(),revision:random(),owner:random(),
    artifact:random(),earliest:100,latest:160,landed:null,evidence:random()};
  const missing={...r,source:'pr',earliest:null,latest:null,evidence:random()};
  const credit={...missing,source:'recognition',landed:140};
  const info=rows=>classifyHistory(rows).cases[0];
  assert.deepEqual(info([r,{...r,earliest:130}]).interval,[100,160]);
  assert.equal(info([missing,credit]).status,'insufficient');
  assert.equal(info([missing,credit,r]).status,'partial');
  assert.equal(info([missing,credit,r]).recognized,true);
  assert.equal(info([r,{...credit,landed:99}]).status,'conflict');
  assert.equal(info([r,{...r,owner:random()}]).status,'conflict');
  assert.equal(info([r,{...r,revision:random()}]).status,'bounded');
  assert.equal(classifyHistory([r,{...r,revision:random()},{...r,member:random()}]).cases.length,3);
  assert.throws(()=>classifyHistory([{...r,source:'queue'}]));
  assert.throws(()=>classifyHistory([{...r,raw:'private'}]));
  const rows=[r,credit,missing,{...r,revision:random()},{...r,owner:random()}];
  assert.deepEqual(classifyHistory(rows),classifyHistory([...rows,...rows].reverse()));
});
