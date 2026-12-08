// Native fixture adapter: derive the existing expansion receipt ordinal from
// independently signed synthetic submission evidence. This does not change 046.
import assert from 'node:assert/strict';
import { fileURLToPath } from 'node:url';
import { ROUTES } from '../../lib/recognition/expansion/routes.mjs';
import { factDigest,hash,sha256 } from '../../lib/recognition/expansion/wire.mjs';
import { measureProofPair } from '../../lib/recognition/expansion/proof-shortening.mjs';
import { world,makePacket,h } from './recognition-expansion-fixtures.mjs';
import { priorityWorld } from './recognition-submission-priority-fixtures.mjs';

const actors=['github:18446744073709551614','github:18446744073709551615'];
const metricPath=fileURLToPath(new URL('../../tools/prooflen.py',import.meta.url));
function textProof(n){return Buffer.from('theorem shorteningFixture : True := by\n'+
  Array.from({length:n},(_,i)=>`  have witness${i} : True := True.intro\n`).join('')+'  exact True.intro\n');}
export function nativeEvidence(){
  // Deliberately fictional proofs: actual byte lengths, but the independent
  // checker outcome, assurance and resource control receipts are synthetic.
  const baseline=textProof(36),candidate=textProof(28),measurement=measureProofPair(metricPath,baseline,candidate);
  const statementDigest=sha256('theorem shorteningFixture : True');
  const initial=world(),domains=initial.domains.map(d=>({...d,targetId:'fixture-interval-cover'}));
  const e01=domains.find(d=>d.category==='E01');
  e01.referenceDigest=statementDigest;e01.baselineArtifactDigest=measurement.baselineDigest;
  e01.metric.protocolDigest=hash(['lts.fixture.e01.frozen-metric.v1',measurement.metricDigest]);
  e01.metric.baseline=e01.metric.pairIds.map(()=>measurement.baselineChars);
  e01.metric.milestones=e01.metric.milestones.map((m,i)=>({...m,minimumAbsolute:[20,100,200,300,400][i],minimumRelativeBps:[500,1500,3500,6000,8000][i]}));
  const w=world({domains});
  const pw=priorityWorld({asOf:w.config.asOf,through:58,policyDigestOverride:w.config.policyDigest});
  const subjects=domains.map((d,i)=>{
    const k=name=>h(d.anchorDigest+':'+name),category=d.category;
    return {category,effectDigest:k('canonical-achievement'),artifactDigest:category==='E01'?measurement.candidateDigest:k('candidate'),
      claimDigest:ROUTES[category].predicates.includes('relation:same-claim')?d.referenceDigest:k('eventual-claim'),
      targetId:d.targetId,actorId:'github:100',from:40+i%10,checkedAt:60+(44-i)%20,
      verificationDigest:k('verdict'),channel:['github-pr','registered-branch','site-receipt'][i%3]};
  });
  const entries=subjects.map(s=>pw.entry({...s,label:s.category}));
  const short=subjects.find(s=>s.category==='E01');
  // Later alias checked before the original; no new pool or faster-lane priority.
  entries.push(pw.entry({...short,label:'E01-later-equivalent',channel:short.channel==='site-receipt'?'github-pr':'site-receipt',
    actorId:'github:999',from:short.from+1,checkedAt:short.from+2,verificationDigest:h('synthetic later alias existing check')}));
  const priority=pw.review(entries.toReversed());
  assert.equal(priority.status,'complete-priority-review');assert.equal(priority.decisions.length,45);
  const byEffect=new Map(priority.decisions.map(d=>[d.effectDigest,d]));
  const packets=subjects.map(s=>{
    const d=byEffect.get(s.effectDigest);assert.equal(d.status,'priority-selected');const selected=d.selection;
    assert.equal(selected.actorId,s.actorId);assert.equal(selected.artifactDigest,s.artifactDigest);assert.equal(selected.policyDigest,w.config.policyDigest);
    assert.equal(selected.admittedFrom,s.from);assert.equal(selected.admittedThrough,s.from);assert.deepEqual(selected.verificationDigests,[s.verificationDigest]);
    const options={eventOrdinal:selected.admittedFrom,beneficiaries:actors,outcome:o=>{
      o.candidateArtifactDigest=selected.artifactDigest;o.claimDigest=selected.claimDigest;o.verificationDigest=selected.verificationDigests[0];o.observedActors=[selected.actorId];
    }};
    if(s.category==='E01')options.comparison=x=>{for(const m of x.measurements.pairs)m.candidate=measurement.candidateChars;};
    const packet=makePacket(w,s.category,options),proposed=w.evaluator.prepareAccounting(packet);
    assert.equal(proposed.candidate?.amountMinor,300,`${s.category} fixture must retain 3.00 and exact accounting bindings`);
    return packet;
  });
  const independent=priorityWorld({shortening:true,metricDigest:measurement.metricDigest,claimDigestOverride:statementDigest});
  const shortened=independent.shorteningReview([{...short,label:'measured-E01',chars:measurement.candidateChars}],
    {anchorChars:measurement.baselineChars,anchorArtifactDigest:measurement.baselineDigest});
  assert.equal(shortened.status,'complete-shortening-reference');assert.equal(shortened.totalMarginalMinor,300);
  const audit={schema:'lts.native.synthetic-admission-audit.v1',earned:false,postingAuthorized:false,
    priorityCutDigest:priority.cutDigest,rows:subjects.map(s=>({category:s.category,achievementDigest:s.effectDigest,
      selection:byEffect.get(s.effectDigest).selection})),
    shortening:{...measurement,baselineText:baseline.toString('utf8'),candidateText:candidate.toString('utf8'),
      marginalMinor:shortened.totalMarginalMinor,earliestAdmittedOrdinal:short.from,laterAliasAdmittedOrdinal:short.from+1,
      firstCheckedOrdinal:short.checkedAt,laterAliasCheckedOrdinal:short.from+2}};
  return {w,packets,audit};
}
