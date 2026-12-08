"""Actual PostgreSQL 16 shadow-only tests, including the native publication reader.
No external services, production state, historical intake, or issuance.
"""
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,subprocess,unittest
import test_recognition_unified_postgres as old
import test_recognition_rotating_postgres as rotating
from test_recognition_overlap_reference import descriptor_rows,retained,fixture
import journal_reconcile as jr
import overlap_reconcile as orc
import unified_reconcile as ur
from native_publication import same_authorization
from shadow_publication import ShadowPublication,reconciler,READER
from records import RecordReader,encode
W=old.WRITER; C=old.CUSTODIAN; S=old.SCORER

def export(db):
 # One repeatable SQL snapshot for the new reservation census and all postings.
 q=f"""select jsonb_build_object('movements',coalesce((select jsonb_agg(to_jsonb(m)||jsonb_build_object('payload',v.payload,'scorer_previous',v.previous_movement_digest,'authorization',to_jsonb(a)) order by m.sequence) from {W}.movements m join {W}.valuations v on v.digest=m.valuation_digest join {W}.authorizations a on a.id=m.authorization_id),'[]'::jsonb),
 'outbox',coalesce((select jsonb_agg(to_jsonb(o)) from lts_recognition_projection.outbox o),'[]'::jsonb),
 'origins',coalesce((select jsonb_agg(to_jsonb(o)) from {W}.unified_origins o),'[]'::jsonb),
 'units',coalesce((select jsonb_agg(to_jsonb(u)) from {W}.unified_origin_units u),'[]'::jsonb),
 'activity',coalesce((select jsonb_agg(to_jsonb(a)) from lts_recognition_projection.beneficiary_activity a),'[]'::jsonb),
 'totals',coalesce((select jsonb_agg(to_jsonb(t)) from lts_recognition_projection.beneficiary_totals t),'[]'::jsonb),
 'active_cut',(select active_cut from {W}.unified_state where singleton),
 'overlap_links',coalesce((select jsonb_agg(to_jsonb(l)) from {W}.overlap_links l),'[]'::jsonb),
 'priority_pins',coalesce((select jsonb_agg(to_jsonb(p)) from {W}.overlap_priority_cuts p),'[]'::jsonb),
 'reserved_entries',coalesce((select jsonb_agg(to_jsonb(e)) from {W}.unified_entries e),'[]'::jsonb),
 'reserved_units',coalesce((select jsonb_agg(to_jsonb(u)) from {W}.unified_cut_units u),'[]'::jsonb),
 'bound_authorizations',coalesce((select jsonb_agg(to_jsonb(a)) from {W}.unified_authorizations a),'[]'::jsonb))"""
 return json.loads(db.psql('-c',q))

def rows(cut):return jr.exact_json(cut['wire'])['entries']

def record_value(v,d):
 return {**{k:v[k] for k in ('amountMinor','band','policyRevision','policyDigest','evidenceDigest','ruleId')},'resultDigest':d,
 'allocations':[{'contributorId':a['beneficiaryId'],'amountMinor':a['minor']} for a in v['allocations']]}

def public_record(v,d,category,title,target,explanation,actors):
 return {'id':v['workId'],'targetId':target,'title':title,'summary':'Synthetic independently reconciled original. No award was issued.',
 'category':{'id':category,'title':title},'capturedAt':datetime.now(timezone.utc).isoformat(timespec='seconds').replace('+00:00','Z'),
 'status':'recognized','provenance':'synthetic','contributors':[{'id':a['beneficiaryId'],'handle':actors[a['beneficiaryId']],'role':'Synthetic fixture beneficiary'} for a in v['allocations']],
 'evidence':[],'valuation':{**record_value(v,d),'explanation':explanation},'accounting':'disabled','earned':False}

class OverlapPostgres(unittest.TestCase):
 setUpClass=classmethod(old.UnifiedPostgres.setUpClass.__func__)
 descriptor=old.UnifiedPostgres.descriptor;seal=old.UnifiedPostgres.seal
 stage=old.UnifiedPostgres.stage;authorize=old.UnifiedPostgres.authorize;apply=old.UnifiedPostgres.apply
 prior=rotating.RotatingPostgres.prior
 def fresh(self):
  root,db=rotating.RotatingPostgres.fresh(self)
  db.psql('-c',f"set {W}.mode='shadow'",'-f',old.MIG/'051_recognition_overlapping_cuts_shadow.sql',timeout=90)
  return root,db
 def register_open(self,db,bundle):
  wire=jr.exact_json(bundle['wire']);p=jr.verify_bundle(bundle)['policy']
  self.assertEqual(old.call(db,C,'register_expansion_policy',(wire['policyWire'],wire['registryWire'],jr.canonical(wire['approval']),jr.fact(wire['approval'],'expansion-calibration'))),jr.digest(p))
  cov=jr.coverage_input();self.assertGreater(int(old.call(db,C,'activate_expansion_cut',(bundle['wire'],bundle['digest'],cov['wire'],cov['digest']))),0)
 def admit(self,db,c,p,role=C):return old.call(db,role,'activate_overlap_opening',(c['wire'],c['digest'],p['wire'],p['digest']))
 def successor_input(self,root,db,mode,ordinal,c,expected):
  prior,inc=self.prior(db,expected);p=root/'booked-prior.json';p.write_text(jr.canonical(prior));bundle=old.cli(self.node,'tests/fixtures/recognition-overlap-expansion.mjs',mode,p,ordinal)
  ds,positive,verified=descriptor_rows(bundle);doc=jr.exact_json(c['wire']);doc['expansionCutDigest']=bundle['digest'];cut=old.repack(doc)
  self.assertEqual({d['valuationDigest'] for d in ds},{e['valuationDigest'] for e in rows(cut)})
  cov=jr.coverage_input(incumbents=inc)
  for d,r in retained(positive).items():self.assertEqual(old.call(db,S,'stage_overlap_valuation',(bundle['digest'],r['payload'],d)),'t')
  return bundle,cov,cut,retained(positive),verified
 def rotate(self,db,parent,bundle,cov,c,p,role=C):return old.call(db,role,'activate_overlap_successor',(parent['digest'],bundle['wire'],bundle['digest'],cov['wire'],cov['digest'],c['wire'],c['digest'],p['wire'],p['digest']))
 def grant(self,db,e):
  event='fixture:overlap-'+e['valuationDigest'];self.assertEqual(self.authorize(db,e,event)['status'],'authorization_recorded');return event
 def post(self,db,event):
  x=self.apply(db,event);self.assertEqual(x['status'],'hypothetical_recorded');self.assertFalse(x['earned']);self.assertEqual(self.apply(db,event)['status'],'exact_replay');return x
 def project(self,db):
  x=json.loads(db.call('lts_recognition_projector','lts_recognition_projection','apply_batch',(500,)));self.assertEqual(x['status'],'ok');self.assertFalse(x['earned']);return x['projected']
 def opening(self):
  root,db=self.fresh();bs,cuts,pins,positive=fixture(root);self.register_open(db,bs[0]);first=rows(cuts[0])[0];r=retained(positive);expected={first['valuationDigest']:r[first['valuationDigest']]};v=expected[first['valuationDigest']]
  self.stage(db,v['payload'],first['valuationDigest'],v['accountingDigest']);self.assertEqual(self.admit(db,cuts[0],pins[0]),'t');return root,db,cuts,pins,expected
 def test_three_cuts_old_authorization_settles_after_two_successors(self):
  root,db,c,p,expected=self.opening();old_event=self.grant(db,rows(c[0])[0]);chain=[c[0]]
  b,k,nextcut,more,_=self.successor_input(root,db,'second',45,c[1],expected)
  self.assertEqual(self.rotate(db,chain[-1],b,k,nextcut,p[1]),'t');self.assertEqual(self.rotate(db,chain[-1],b,k,nextcut,p[1]),'f');chain.append(nextcut);expected.update(more)
  event=self.grant(db,rows(nextcut)[0]);self.post(db,event);self.assertEqual(self.project(db),1)
  a=orc.verify_overlap(chain,p[:2],expected,export(db));self.assertEqual((a['pending'],a['totalMinor']),(1,300))
  b,k,nextcut,more,_=self.successor_input(root,db,'third',75,c[2],expected);self.assertEqual(self.rotate(db,chain[-1],b,k,nextcut,p[2]),'t');chain.append(nextcut);expected.update(more)
  self.post(db,self.grant(db,rows(nextcut)[0]));self.post(db,old_event);self.assertEqual(self.project(db),2)
  a=orc.verify_overlap(chain,p,expected,export(db));self.assertEqual((a['cuts'],a['pending'],a['movements'],a['totalMinor']),(3,0,3,900))
 def test_atomic_rollback_and_competing_successor(self):
  root,db,c,p,expected=self.opening();b,k,nextcut,more,_=self.successor_input(root,db,'second',45,c[1],expected);before=export(db)
  doc=jr.exact_json(nextcut['wire']);doc['entries'][0]['selection']['admittedFrom']+=1;changed=old.repack(doc)
  with self.assertRaises(subprocess.CalledProcessError) as err:self.rotate(db,c[0],b,k,changed,p[1])
  self.assertIn('overlap custody census not bound to priority pin',err.exception.stderr);self.assertEqual(export(db),before)
  for role in (old.SCORER,old.ACCOUNTING,old.RUNNER):
   with self.assertRaises(subprocess.CalledProcessError):self.rotate(db,c[0],b,k,nextcut,p[1],role)
  with ThreadPoolExecutor(max_workers=2) as pool:out=list(pool.map(lambda _:self.rotate(db,c[0],b,k,nextcut,p[1]),range(2)))
  self.assertEqual(sorted(out),['f','t']);self.assertEqual(len(export(db)['overlap_links']),1)
  # The exact-retry branch must bind the original coverage digest as well as
  # the selected cut. A changed coverage digest cannot be accepted as replay.
  before_retry=export(db);changed_cov={**k,'digest':'0'*64}
  with self.assertRaises(subprocess.CalledProcessError) as changed_retry:self.rotate(db,c[0],b,changed_cov,nextcut,p[1])
  self.assertIn('overlap parent not active or retired',changed_retry.exception.stderr);self.assertEqual(export(db),before_retry)
  self.assertEqual(db.call(C,W,'withdraw_unified_cut',(nextcut['digest'],)),'t')
  with self.assertRaises(subprocess.CalledProcessError):self.grant(db,rows(c[0])[0])
  self.assertEqual(len(export(db)['movements']),0)
 def test_full_mixed_native_read_across_unsettled_originals(self):
  root,db=self.fresh();bench=old.cli(self.node,'scripts/recognition-integration/evidence.mjs',root/'e02.sqlite');math=old.cli(self.node,'tests/fixtures/recognition-mathematical-lifecycle.mjs',root/'math.sqlite','--native')
  handles={'github:18446744073709551614':'fixture-verifier','github:18446744073709551615':'fixture-prover','github:101':'fixture-marginal-a','github:202':'fixture-marginal-b'}
  pub=ShadowPublication(db,jr.digest('overlap native scratch'),sorted(handles),semantic_frontier_digest=bench['frontierDigest'],semantic_frontier_wire=bench['frontierWire'],mathematical_policies=math['policies'])
  pf=root/'prior.json';pf.write_text('[]');b1=old.cli(self.node,'tests/fixtures/recognition-overlap-expansion.mjs','native-opening',pf,40);b2=old.cli(self.node,'tests/fixtures/recognition-overlap-expansion.mjs','native-successor',pf,45)
  ds,positive,firstv=descriptor_rows(b1);ds2,positive2,_=descriptor_rows(b2);self.assertEqual((len(ds),len(ds2)),(43,1));self.register_open(db,b1)
  expected=retained(positive)
  for d,v in expected.items():self.stage(db,v['payload'],d,v['accountingDigest'])
  incumbents=[]
  for write in bench['writes']:
   binding=write.get('semanticBinding')
   if not binding:continue
   v=json.loads(write['payload']);d=write['digest'];a=binding['accountingDigest'];src=binding['sourceBody'];expected[d]=self.stage(db,write['payload'],d,a)
   pub.bind_effect(d,src,source_digest=binding['sourceDigest'],identity_digest=binding['identityDigest'],accounting_issuer=binding['accountingIssuer'],accounting_digest=a,scope_digest=binding['scopeDigest'],frontier_digest=binding['frontierDigest'])
   ach=jr.digest(['fixture-e02-transition',src['baselineArtifactSha256'],src['candidateArtifactSha256']]);incumbents.append(self.descriptor(v,d,a,binding['sourceDigest'],ach,[jr.digest(['fixture-e02-capability',ach])],src['candidateArtifactSha256'],src['workloadSha256'],src['targetId'],bench['actorIds'][0],41,binding['sourceDigest']))
  pub.activate_general_mathematical_cut(math['cutWire'],math['cutDigest'],math['achievementsWire'],math['achievementsDigest'])
  observed={o['workId']:o['outcome'] for o in math['sourceObservations']}
  for write in math['writes']:
   binding=write['binding'];v=json.loads(write['payload']);d=write['digest'];a=binding['accountingDigest'];dec=json.loads(binding['decisionWire']);comp=json.loads(write['comparisonWire']);o=observed[v['workId']]
   expected[d]=self.stage(db,write['payload'],d,a);pub.bind_mathematical_effect(d,binding['decisionDigest'],a,binding['accountingIssuer'],math['cutDigest'])
   incumbents.append(self.descriptor(v,d,a,binding['decisionDigest'],binding['achievementDigest'],set(comp[5])-set(comp[4]),o['artifactDigest'],o['statementDigest'],dec['targetId'],math['actorIds'][0],dec['ordinal'],o['verificationDigest']))
  other=rows(self.seal(root,db,incumbents,b1));self.assertEqual(len(other),6)
  m=old.cli(self.node,'tests/fixtures/recognition-marginal-journal-fixture.mjs','[800,900,800,600]',b1['digest']);marginal=m['marginal'];mv=ur.marginal(marginal)
  self.assertEqual(old.call(db,C,'activate_marginal_cut',(marginal['wire'],marginal['digest'])),'t')
  for d,r in mv.items():expected[d]=self.stage(db,jr.canonical(r['valuation']),d,r['accountingDigest'])
  other+=rows(m['unified']);f=root/'mixed-priority.json';f.write_text(jr.canonical({'firstDescriptors':ds,'secondDescriptor':ds2[0],'expansionDigests':[b1['digest'],b2['digest']], 'options':{'clock':firstv['policy'],'openingOtherEntries':other,'marginalCutDigest':marginal['digest']}}))
  sealed=old.cli(self.node,'tests/fixtures/recognition-overlap-priority-fixture.mjs',f);cuts,pins=sealed['cuts'],sealed['pins'];self.assertEqual(len(rows(cuts[0])),51);self.assertEqual(self.admit(db,cuts[0],pins[0]),'t')
  # Keep one expansion and the 7.00 marginal movement outstanding. All other
  # opening originals are posted. The 7.00 increment stays behind its 3.00 parent.
  late_exp=ds[0]['valuationDigest'];late_marg=next(d for d,r in mv.items() if r['valuation']['amountMinor']==700);late={late_exp,late_marg};events={e['valuationDigest']:self.grant(db,e) for e in rows(cuts[0])}
  for d,event in events.items():
   if d not in late:self.post(db,event)
  self.assertEqual(self.project(db),49)
  # Install only the actual frozen reader migrations and the new marginal extension.
  for prefix in ('047','036','044','048','052'):
   paths=list(old.MIG.glob(prefix+'_*.sql'));self.assertEqual(len(paths),1,prefix);db.psql('-c',f"set {W}.mode='shadow'",'-f',paths[0],timeout=90)
  pd=jr.digest(firstv['policy']);self.assertEqual(db.call(C,W,'register_expansion_publication_rates',(pd,)),pd)
  md=db.call(C,W,'register_marginal_publication_policy',(marginal['digest'],));self.assertEqual(md,next(iter(mv.values()))['valuation']['policyDigest'])
  for cat in jr.CATEGORIES:pub.policies[('lts-expansion-shadow',firstv['policy']['revision'],pd,'expansion-'+cat.lower()+'-v1')]=jr.BANDS
  pub.policies[('lts-e01-marginal-shadow','fixture-e01-marginal-v1',md,'e01-marginal-cumulative-v1')]=jr.BANDS;pub.policy_digests.update((pd,md));pub.overlap_native=True
  names=json.loads((old.ROOT/'lib/recognition/expansion/public-category-names.json').read_text());available=bench['records']+math['records'];record_map={r['valuation']['resultDigest']:r for r in available if r.get('valuation') and r['status']=='recognized'}
  def expand_records(verified):
   for e in verified['entries'].values():
    v=e['valuation'];d=e['valuationDigest'];cat=e['category'];record_map[d]=public_record(v,d,cat,names[cat],e['targetId'],[{'label':'Point status','detail':'Synthetic shadow movement. No award was issued.'}],handles)
  expand_records(firstv)
  for row in jr.exact_json(marginal['wire'])['rows']:
   if row['valuation'] is None:continue
   v=row['valuation'];d=row['valuationDigest'];ex=[{'label':'Normalized proof length','detail':f"{row['previousBestChars']} to {row['bestChars']} characters."},{'label':'Marginal valuation','detail':f"{row['marginalMinor']} minor units; cumulative value {row['cumulativeMinor']} minor units."},{'label':'Submission priority','detail':f"Authenticated synthetic admission ordinal {row['selection']['admittedFrom']}; checking order does not determine priority."},{'label':'Point status','detail':'Synthetic shadow movement. No award was issued.'}]
   record_map[d]=public_record(v,d,'E01','Meaningfully shorter proof',row['selection']['targetId'],ex,handles)
  comparisons={w['workId']:w['comparisonWire'] for w in math['writes']};chain=[cuts[0]];pin_chain=[pins[0]];token='a'*64
  def audit_source(sources,cut):
   x=export(db);audit=orc.verify_overlap(chain,pin_chain,expected,x,marginal);by={r['digest']:r for r in x['movements']}
   if not cut['base_generation']:jr.need({r['movement_digest'] for r in sources}==set(by),'native complete census differs')
   def exact(row,value):
    bound=by.get(row['movement_digest']);jr.need(bound is not None and row['payload']==bound['payload'] and row['valuation_digest']==bound['valuation_digest'] and row['sequence']==bound['sequence'] and same_authorization(row['authorization'],bound['authorization']) and row['expiry_passed_at_recording'] is False,'native exact journal differs');return value['amountMinor']
   for row in sources:exact(row,json.loads(row['payload']))
   return exact
  pub.expansion_reconciler=audit_source
  def publish(want_count,want_total):
   x=export(db);audit=orc.verify_overlap(chain,pin_chain,expected,x,marginal);self.assertEqual((audit['movements'],audit['totalMinor']),(want_count,want_total))
   posted={r['valuation_digest'] for r in x['movements']};records=[record_map[d] for d in sorted(posted)];self.assertEqual(len(records),want_count)
   pub.manifest=hashlib.sha256(encode(records).encode()).hexdigest();members=json.dumps(sorted(pub.actors),separators=(',',':'));pub.scope=jr.hash_text(f'local-shadow-publication:{pub.manifest}:{pub.policy_digest}:{members}');pub.authority=jr.hash_text(f'disposable-local-custody:{pub.scope}');pub.epoch=int(pub.control('advance_epoch',(pub.scope,pub.epoch+1,pub.authority)));pub.save_floor(pub.epoch);pub.previous=None
   self.assertEqual(pub.control('pin_publication_policies',(pub.epoch,pub.scope,pub.policy_digest,json.dumps(sorted(pub.policy_digests)),pub.authority)),reconciler.policy_set_digest(pub.policy_digest,pub.policy_digests));self.assertTrue(pub.renew())
   reader=RecordReader(pub,records,READER,token,comparison_witnesses=comparisons,already_installed=True)
   result=pub.read('leaderboard',(None,None,None,None,100));self.assertEqual({r['beneficiary_id']:r['amount_minor'] for r in result['items']},audit['balances'])
   for d in posted:
    record=record_map[d];status,payload=reader.read('/recognition/v1/records?view=work&id='+record['id']+'&limit=1');self.assertEqual(status,200);self.assertEqual(payload['schema'],'lts.recognition.public.v4');self.assertEqual(payload['records'],[record]);self.assertFalse(payload['records'][0]['earned'])
   return reader
  publish(49,18830)
  b,k,c2,more,v2=self.successor_input(root,db,'native-successor',45,cuts[1],expected);self.assertEqual(self.rotate(db,chain[-1],b,k,c2,pins[1]),'t');chain.append(c2);pin_chain.append(pins[1]);expected.update(more);expand_records(v2)
  self.post(db,self.grant(db,rows(c2)[0]));self.assertEqual(self.project(db),1);publish(50,19130)
  for d in sorted(late):self.post(db,events[d])
  self.assertEqual(self.project(db),2);reader=publish(52,20130);self.assertEqual(len({record['category']['id'] for record in record_map.values()}),50)
  self.assertEqual(db.call(C,W,'withdraw_unified_cut',(c2['digest'],)),'t');status,payload=reader.read('/recognition/v1/records?view=work&id='+record_map[late_marg]['id']+'&limit=1');self.assertEqual(status,503)
  print('Actual overlapping native read: 49 -> 50 -> 52 movements; 201.30 hypothetical points; no earned points.',flush=True)

if __name__=='__main__':unittest.main(testRunner=unittest.TextTestRunner(verbosity=2,resultclass=old.Result))
