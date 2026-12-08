import { generateKeyPairSync } from 'node:crypto';
import { ROUTES, BASE_REVISION } from '../../lib/recognition/expansion/routes.mjs';
import { createExpansionEvaluator, RECEIPT_KINDS, domainDigest, scopeId, packetDigest } from '../../lib/recognition/expansion/evaluator.mjs';
import { sha256, sorted, factDigest, signFact, canonical } from '../../lib/recognition/expansion/wire.mjs';
export const h=s=>sha256(String(s));
export const clone=x=>JSON.parse(JSON.stringify(x));
const requiredGuards={E01:['checker_cpu','peak_memory'],E03:['checker_cpu','throughput'],E04:['checker_cpu','peak_memory','failed_tasks'],E05:['checker_cpu','peak_memory'],F04:['incorrect_tasks'],F07:['throughput','tail_latency','failed_tasks'],F09:['incorrect_tasks']};
const directions={equivalent:['backward','forward'],'strict-strengthening':['strict','stronger-to-weaker'],'strict-extension':['nonvacuous','strict'],'discharges-obligation':['discharges'],'sufficient-to-target':['sufficient-to-target'],'enables-path':['enables-path'],'assembled-capability':['enables-path'],'faithful-statement':['fidelity'],'faithful-interface':['fidelity'],'catalogue-equivalence':['equivalent-entry'],'same-claim':['same-claim']};
export function domain(category,label=category){
  const s=ROUTES[category];
  const before=[h(label+':already-established')], potential=sorted(Array.from({length:5},(_,i)=>h(label+':useful-unit:'+i)));
  const d={category,anchorDigest:h(label+':canonical-effect'),targetId:'fixture:shared-mathematical-problem',contextDigest:h(label+':comparison-context'),referenceDigest:h(label+':claim-or-corpus'),baselineArtifactDigest:h(label+':last-released-baseline'),accountingScopeDigest:h(label+':complete-accounting-scope'),registeredOrdinal:10,units:sorted([...before,...potential]),before,
    aliases:[{alias:h(label+':equivalent-bundle'),units:potential.slice(0,2)},{alias:h(label+':redundant-lemma'),units:[potential[0]]}],programmeDigest:s.predicates.includes('programme')?h(label+':programme'):null,metric:null,bound:null};
  if(s.engine.startsWith('metric:')){
    const [,metric,direction]=s.engine.split(':');
    const pairIds=sorted([0,1,2].map(i=>h(label+':pair:'+i)));
    d.metric={metric,direction,protocolDigest:h(label+':protocol'),pairIds,baselineRunIds:pairIds.map(x=>h(x+':baseline-run')),baseline:[1000,1100,1200],
      milestones:potential.map((unit,i)=>({unit,minimumAbsolute:50*(i+1),minimumRelativeBps:500*(i+1)})),
      guardrails:requiredGuards[category].map(metric=>({metric,direction:metric==='throughput'?'up':'down',baseline:[100,100,100],maxRegressionBps:0}))};
  }
  if(s.engine==='bound')d.bound={direction:'lower',oldNumerator:10,denominator:2,unitDigest:h(label+':bound-unit'),milestones:potential.map((unit,i)=>({unit,minimumAbsolute:2*(i+1)}))};
  return d;
}
export function world({domains=Object.keys(ROUTES).map(id=>domain(id)),changePolicy=null,asOf=90,cutId=h('synthetic-complete-cut'),keyAliases={},grantOverrides={}}={}){
  const registry={schema:'lts.expansion.registry.v1',domains};
  const registryBytes=Buffer.from(canonical(registry,2*1024*1024)),registryDigest=sha256(registryBytes);
  const policy={schema:'lts.expansion.policy.v1',mode:'synthetic-shadow-only',baseRevision:BASE_REVISION,revision:'fixture-expansion-0.1.0',registryDigest,clockDomainDigest:h('synthetic-clock'),effectiveFrom:20,effectiveBefore:80,
    cohorts:{development:h('fictional-dev'),calibration:h('fictional-calibration'),holdout:h('fictional-holdout'),adversarial:h('fictional-adversarial')},
    rules:[...new Set(domains.map(d=>d.category))].map(category=>({category,thresholds:[{minimumUnits:1,band:'limited'},{minimumUnits:2,band:'substantive'},{minimumUnits:3,band:'material'},{minimumUnits:4,band:'major'}],exceptionalFrom:5,exceptionalRateMinor:730}))};
  if(changePolicy)changePolicy(policy);
  const policyBytes=Buffer.from(canonical(policy,256*1024)),policyDigest=sha256(policyBytes);
  const keys=Object.fromEntries(Object.keys(RECEIPT_KINDS).map(kind=>[kind,generateKeyPairSync('ed25519')]));
  for(const [alias,origin] of Object.entries(keyAliases))keys[alias]=keys[origin];
  const trust=new Map(Object.entries(RECEIPT_KINDS).map(([name,kind])=>['fixture:'+name,{kind,publicKey:keys[name].publicKey,validFrom:1,validThrough:100,revokedAt:null,...grantOverrides[name]}]));
  const sign=(kind,body)=>signFact('fixture:'+kind,RECEIPT_KINDS[kind],body,keys[kind].privateKey);
  const approval=sign('approval',{policyDigest,registryDigest,qualification:'synthetic-only',validationDigest:h('fictional-validation'),authorizationDigest:h('fictional-authorization')});
  const config={policyBytes,registryBytes,policyDigest,registryDigest,approval,trust,asOf,cutId};
  return {config,evaluator:createExpansionEvaluator(config),policy,registry,domains,sign,keys};
}
export function detailsFor(d,o,newUnits,options={}){
  const s=ROUTES[d.category], k=name=>h(d.category+':witness:'+name), prior=k('prior-source'), sourceArgs=s.predicates.find(x=>x.startsWith('source:'))?.split(':')[1];
  const detail={};
  for(const pred of s.predicates){const [name,arg]=pred.split(':');let v;
    switch(name){
      case 'proof':v={claimDigest:o.claimDigest,artifactDigest:o.candidateArtifactDigest,verdictDigest:o.verificationDigest,polarity:'proof'};break;
      case 'source':v={sourceDigest:prior,corpusDigest:d.referenceDigest,sourceOrdinal:15,type:arg,sourceWitnessDigest:k('published-source')};break;
      case 'rights':v={artifactDigest:sourceArgs?prior:o.candidateArtifactDigest,disposition:'permitted',licenseEvidenceDigest:k('license')};break;
      case 'authorship':v={originalSourceDigest:prior,originalAuthorsDigest:k('authors'),attributionEvidenceDigest:k('attribution')};break;
      case 'relation':v={referenceDigest:d.referenceDigest,claimDigest:o.claimDigest,contextDigest:d.contextDigest,relation:arg,directions:directions[arg],relationWitnessDigest:k('relation')};break;
      case 'lineage':v={registeredLineageDigest:d.referenceDigest,obligationDigest:o.claimDigest,lineageWitnessDigest:k('lineage'),legacyEffectMapDigest:k('legacy-scope'),polarity:'proof'};break;
      case 'bound':v={direction:d.bound.direction,oldNumerator:d.bound.oldNumerator,newNumerator:d.bound.oldNumerator+(d.bound.direction==='lower'?1:-1)*newUnits.length*2,denominator:d.bound.denominator,unitDigest:d.bound.unitDigest,proofDigest:k('bound-proof')};break;
      case 'method':v={priorMethodDigest:k('old-method'),newMethodDigest:k('new-method'),corpusDigest:d.contextDigest,independentCapabilityWitness:k('novel-capability')};break;
      case 'transfer':v={originDigest:prior,useDigest:o.candidateArtifactDigest,originOrdinal:15,useOrdinal:o.eventOrdinal,contextDigest:d.contextDigest,kind:arg,linkWitnessDigest:k('link'),independentValidationDigest:k('transfer-validation'),originActor:'github:100',useActor:'github:200'};break;
      case 'assembly':v={components:sorted([k('part-a'),k('part-b')]),attributionGraphDigest:k('graph'),newCapabilityWitness:k('assembly-capability')};break;
      case 'negative':v={subjectDigest:d.referenceDigest,contextDigest:d.contextDigest,kind:arg,witnessDigest:k('negative'),affectedUnits:newUnits,
        certificate:arg==='counterexample'?{type:'counterexample',witnessDigest:k('negative'),assumptionsSatisfied:true,claimViolated:true}:arg==='excluded-domain'?{type:'exhaustive-search',domainDigest:d.referenceDigest,coverageDigest:k('coverage'),expected:100,examined:100,unknown:0,complete:true}:{type:'verified-consequence',invalidityEvidenceDigest:k('invalidity'),consequenceEvidenceDigest:k('consequence')}};break;
      case 'search':v={corpusDigest:d.referenceDigest,cutoffOrdinal:30,searched:sorted([...d.before,...newUnits]),unsearched:d.units.filter(u=>![...d.before,...newUnits].includes(u)),methodDigest:k('method'),queryDigest:k('query'),coverageWitnessDigest:k('coverage')};break;
      case 'fidelity':v={sourceDigest:prior,referenceDigest:d.referenceDigest,formalClaimDigest:o.claimDigest,contextDigest:d.contextDigest,relation:arg??'faithful',witnessDigest:k('fidelity')};break;
      case 'confirmation':v={priorMethodDigest:k('old-method'),newMethodDigest:k('new-method'),priorDataDigest:k('old-data'),newDataDigest:k('new-data'),independenceWitnessDigest:k('independence'),controlDigest:k('control'),claimDigest:d.referenceDigest};break;
      case 'repair':v={beforeArtifactDigest:d.baselineArtifactDigest,afterArtifactDigest:o.candidateArtifactDigest,referenceDigest:d.referenceDigest,errorWitnessDigest:s.predicates.some(x=>x.startsWith('negative:'))?k('negative'):k('error'),repairWitnessDigest:k('repair'),verificationDigest:o.verificationDigest};break;
      case 'reproduction':v={environmentDigest:d.contextDigest,expectedDigest:k('expected'),beforeOutputDigest:k('failure'),afterOutputDigest:['D09','E05'].includes(d.category)?k('expected'):k('failure'),independentRunDigests:sorted([k('run-a'),k('run-b')]),verificationDigest:o.verificationDigest};break;
      case 'assurance':v={contextDigest:d.contextDigest,beforeAssuranceDigest:k('assurance'),afterAssuranceDigest:k('assurance'),equivalenceWitnessDigest:k('assurance-proof')};break;
      case 'release':v={baselineArtifactDigest:d.baselineArtifactDigest,candidateArtifactDigest:o.candidateArtifactDigest,releaseFrontierDigest:d.contextDigest,releaseWitnessDigest:k('released')};break;
      case 'practical':v={contextDigest:d.contextDigest,representativeTaskDigest:k('task'),benefitWitnessDigest:k('benefit'),independentControlDigest:k('control')};break;
      case 'dependency':v={beforeGraphDigest:k('old-graph'),afterGraphDigest:k('new-graph'),functionalityDigest:d.referenceDigest,graphComparisonDigest:k('graph-proof')};break;
      case 'unique-use':v={uses:newUnits.map((unit,i)=>({unit,targetDigest:k('consumer-target'+i),sourceDigest:prior,useArtifactDigest:k('independent-use'+i),adopter:'github:'+(300+i),outcomeDigest:k('consumer-outcome'+i)}))};break;
      case 'programme':v={programmeDigest:d.programmeDigest,deliverableDigest:o.candidateArtifactDigest,outcomeWitnessDigest:k('delivery'),authorizedOutcome:true};break;
      case 'cohort':v={cohortDigest:d.contextDigest,taskSpecDigest:d.referenceDigest,protocolDigest:d.metric?.protocolDigest??k('cohort-protocol'),beforeArtifactDigest:d.baselineArtifactDigest,afterArtifactDigest:o.candidateArtifactDigest,taskOutcomeDigest:k('cohort-result')};break;
      case 'restricted':v={pointerDigest:k('private-pointer'),custodyDigest:k('private-custody'),accessDisposition:'restricted-authorized-verification-only',verifiedArtifactDigest:o.candidateArtifactDigest};break;
      case 'disposition':v={status:'upheld',artifactDigest:o.candidateArtifactDigest,decisionEvidenceDigest:k('adjudication')};break;
      case 'compensation':v={programmeDigest:d.programmeDigest,disposition:'uncompensated-effect',evidenceDigest:k('compensation')};break;
      default:throw new Error('unknown fixture predicate '+name);
    }
    detail[name]=v;
  }
  return detail;
}
export function makePacket(w,category,opts={}){
  const d=opts.domain??w.domains.find(x=>x.category===category),s=ROUTES[category],k=name=>h(d.anchorDigest+':'+name), count=opts.count??2;
  const newUnits=d.units.filter(u=>!d.before.includes(u)).slice(0,count);
  const f={registryDigest:w.config.registryDigest,domainDigest:domainDigest(d),cutId:w.config.cutId,before:d.before,baselineArtifactDigest:d.baselineArtifactDigest,contextDigest:d.contextDigest};
  if(opts.frontier)opts.frontier(f);
  const frontier=w.sign('frontier',f);
  const o={domainDigest:f.domainDigest,frontierDigest:factDigest(frontier),candidateArtifactDigest:k(opts.label??'candidate'),claimDigest:s.predicates.includes('relation:same-claim')?d.referenceDigest:k('eventual-claim'),verificationDigest:k('verdict'),contextDigest:d.contextDigest,eventOrdinal:opts.eventOrdinal??40,observedActors:['github:100']};
  if(opts.outcome)opts.outcome(o);
  const outcome=w.sign('outcome',o);
  const cl={subjectDigest:factDigest(outcome),clockDomainDigest:w.policy.clockDomainDigest,eventOrdinal:o.eventOrdinal};
  if(opts.clock)opts.clock(cl);
  const clock=w.sign('clock',cl);
  let measurements=null;
  if(d.metric){
    const m=d.metric;
    // Gain that meets exactly the first count milestones across all matched repeats.
    const gain=count===0?0:Math.ceil(Math.max(m.milestones[count-1].minimumAbsolute,Math.max(...m.baseline)*m.milestones[count-1].minimumRelativeBps/10000));
    measurements={protocolDigest:m.protocolDigest,pairs:m.pairIds.map((pairId,i)=>({pairId,baselineRunId:m.baselineRunIds[i],candidateRunId:k('candidate-run-'+i+(opts.label??'')),baselineArtifactDigest:d.baselineArtifactDigest,candidateArtifactDigest:o.candidateArtifactDigest,contextDigest:d.contextDigest,baseline:m.baseline[i],candidate:m.baseline[i]+(m.direction==='down'?-1:1)*gain,guards:m.guardrails.map(g=>({metric:g.metric,baseline:g.baseline[i],candidate:g.baseline[i]}))}))};
  }
  const x={outcomeDigest:factDigest(outcome),frontierDigest:factDigest(frontier),achievementDigest:opts.achievementDigest??k('canonical-achievement'),witnessedFacts:Object.fromEntries(s.facts.map(key=>[key,k(key)])),details:detailsFor(d,o,newUnits),attained:sorted([...d.before,...newUnits]),measurements};
  if(opts.comparison)opts.comparison(x,d,o);
  const comparison=w.sign('comparison',x);
  const beneficiaries=sorted(opts.beneficiaries??['github:101','github:202']);
  const i={outcomeDigest:factDigest(outcome),comparisonDigest:factDigest(comparison),observedActors:o.observedActors,beneficiaries,ownership:beneficiaries.length===1?'sole':'joint-equal-complete',ownershipWitnessDigest:k('complete-ownership')};
  if(opts.identity)opts.identity(i);
  const identity=w.sign('identity',i);
  const packet={frontier,outcome,clock,comparison,identity,accounting:null};
  const proposal=w.evaluator.prepareAccounting(packet);
  if(proposal.candidate){
    const a={workId:proposal.workId,achievementDigest:proposal.achievementDigest,candidateDigest:proposal.candidateDigest,policyDigest:w.config.policyDigest,accountingScopeDigest:d.accountingScopeDigest,cutId:w.config.cutId,disposition:opts.accountingDisposition??'clear'};
    if(opts.accounting)opts.accounting(a);
    packet.accounting=w.sign('accounting',a);
  }
  return packet;
}
export function cutFor(w,packets,{prior=[],unresolvedEffects=[],unresolvedAchievements=[],mutate}={}){
  const c={cutId:w.config.cutId,policyDigest:w.config.policyDigest,registryDigest:w.config.registryDigest,members:sorted(packets.map(packetDigest)),prior,unresolvedEffects:sorted(unresolvedEffects),unresolvedAchievements:sorted(unresolvedAchievements),complete:true};
  if(mutate)mutate(c);
  return w.sign('cut',c);
}
export function review(w,packets,options={}){return w.evaluator.reviewCompleteCut(packets,cutFor(w,packets,options));}
export const positiveRows=r=>r.records.filter(row=>row.status==='hypothetical');
export const total=r=>positiveRows(r).reduce((s,row)=>s+row.valuation.amountMinor,0);
export const priorFor=(w,p)=>{const a=w.evaluator.prepareAccounting(p);return {workId:a.workId,achievementDigest:a.achievementDigest,newUnits:a.newUnits,basisDigest:a.basisDigest};};
