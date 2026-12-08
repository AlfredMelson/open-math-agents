"""Independent receipt-derived reference scenarios. No PostgreSQL qualification."""
from copy import deepcopy
import json,os,shutil,subprocess,sys,tempfile,unittest
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts/recognition-expansion'))
import journal_reconcile as jr
import overlap_reconcile as orc
import unified_reconcile as ur
from test_recognition_unified_reference import reference_export,repack

def cli(name,*args):
 return json.loads(subprocess.run([shutil.which('node'),str(ROOT/name),*map(str,args)],cwd=ROOT,env={'PATH':os.defpath},check=True,capture_output=True,text=True,timeout=90).stdout)
def descriptor_rows(bundle):
 verified=jr.verify_bundle(bundle);wire=jr.exact_json(bundle['wire']);packets={r['receiptDigest']:r['packet'] for r in wire['packets']}
 descriptors=[];positive={}
 for e in verified['entries'].values():
  v=e['valuation'];p=packets[e['receiptDigest']];o=p['outcome']['body'];d=e['valuationDigest'];ad=e['accountingReceiptDigest']
  descriptors.append({'workId':v['workId'],'purposeId':v['purposeId'],'valuationDigest':d,'accountingDigest':ad,'policyDigest':v['policyDigest'],
   'effectDigest':v['achievementDigest'],'units':v['newUnits'],'sourceDigest':jr.fact(p['outcome'],'expansion-outcome'),'artifactDigest':o['candidateArtifactDigest'],
   'claimDigest':o['claimDigest'],'targetId':e['targetId'],'actorId':o['observedActors'][0],'ordinal':o['eventOrdinal'],'verificationDigest':o['verificationDigest']})
  positive[d]={'valuation':v,'accountingDigest':ad}
 return descriptors,positive,verified

def retained(positive):return {d:{'payload':r.get('payload',jr.canonical(r['valuation'])),'accountingDigest':r['accountingDigest']} for d,r in positive.items()}
def fixture(root,modes=('first','second','third'),opening_other=(),marginal_digest=None):
 prior=root/'prior.json';prior.write_text('[]');bundles=[];descriptors=[];positive={};groups=[]
 for mode,ordinal in zip(modes,[40,45,75]):
  b=cli('tests/fixtures/recognition-overlap-expansion.mjs',mode,prior,ordinal);ds,p,v=descriptor_rows(b)
  bundles.append(b);groups.append(ds);descriptors+=ds;positive.update(p)
 clock=jr.verify_bundle(bundles[0])['policy'];opts={'clock':clock,'openingOtherEntries':list(opening_other),'marginalCutDigest':marginal_digest}
 q={'expansionDigests':[b['digest'] for b in bundles],'options':opts}
 if len(groups[0])>1:q.update(firstDescriptors=groups[0],secondDescriptor=groups[1][0])
 else:q['descriptors']=descriptors
 f=root/'priority.json';f.write_text(jr.canonical(q));out=cli('tests/fixtures/recognition-overlap-priority-fixture.mjs',f)
 if any(c['status']!='prepared-overlap-cut' for c in out['cuts']):raise ValueError(out['cuts'])
 return bundles,out['cuts'],out['pins'],positive

def simulate(cuts,pins,positive,order,open_counts):
 all_entries={e['valuationDigest']:(c['digest'],e) for c in cuts for e in jr.exact_json(c['wire'])['entries']}
 doc=jr.exact_json(cuts[0]['wire']);doc['entries']=[all_entries[d][1] for d in order]
 _,x=reference_export(repack(doc),{d:positive[d] for d in order});x['active_cut']=cuts[-1]['digest']
 # Simulate the frozen incumbent writers' original compact, insertion-ordered bytes.
 for row in x['movements']:
  original=positive[row['valuation_digest']]
  if 'payload' in original:row['payload']=original['payload']
 x['overlap_links']=[{'parent_cut':a['digest'],'successor_cut':b['digest'],'opening_count':n,'opening_tail':x['movements'][n-1]['digest'] if n else None,'opening_digest':jr.digest(['reference checkpoint',i,n])} for i,(a,b,n) in enumerate(zip(cuts,cuts[1:],open_counts))]
 x['priority_pins']=[{'digest':p['digest'],'unified_cut':c['digest'],'parent_digest':jr.exact_json(p['wire'])['parentPriorityDigest'],'wire':p['wire']} for p,c in zip(pins,cuts)]
 x['reserved_entries']=[{'valuation_digest':d,'cut_digest':cut,'entry':e} for d,(cut,e) in all_entries.items()]
 x['reserved_units']=[{'cut_digest':cut,'unit_digest':u,'valuation_digest':d} for d,(cut,e) in all_entries.items() for u in e['units']]
 x['bound_authorizations']=[{'authorization_id':r['authorization']['id'],'cut_digest':all_entries[r['valuation_digest']][0],'valuation_digest':r['valuation_digest']} for r in x['movements']]
 return x

class OverlapReference(unittest.TestCase):
 @classmethod
 def setUpClass(cls):
  with tempfile.TemporaryDirectory() as t:cls.b,cls.c,cls.p,cls.v=fixture(Path(t))
  cls.ids=[jr.exact_json(c['wire'])['entries'][0]['valuationDigest'] for c in cls.c];cls.r=retained(cls.v)
 def replay(self,c,p,x):return orc.verify_overlap(c,p,self.r,x)
 def test_later_cut_posts_first_and_old_stays_reserved(self):
  a,b,_=self.ids;x=simulate(self.c[:2],self.p[:2],self.v,[b],[0]);r=orc.verify_overlap(self.c[:2],self.p[:2],{d:self.r[d] for d in (a,b)},x);self.assertEqual((r['reserved'],r['pending'],r['movements'],r['totalMinor']),(2,1,1,300))
 def test_three_cuts_out_of_order(self):
  a,b,c=self.ids;x=simulate(self.c,self.p,self.v,[b,c,a],[0,1]);r=self.replay(self.c,self.p,x);self.assertEqual((r['cuts'],r['reserved'],r['pending'],r['totalMinor']),(3,3,0,900))
 def test_pending_reservation_cannot_disappear(self):
  x=simulate(self.c,self.p,self.v,[self.ids[1]],[0,1]);x['reserved_entries'].pop()
  with self.assertRaises(jr.ReconciliationError):self.replay(self.c,self.p,x)
 def test_future_movement_not_in_opening_prefix(self):
  x=simulate(self.c,self.p,self.v,[self.ids[1]],[1,1]);
  with self.assertRaises(jr.ReconciliationError):self.replay(self.c,self.p,x)
 def test_persistent_units_authorizations_and_pin_bytes(self):
  x=simulate(self.c,self.p,self.v,[self.ids[1]],[0,1])
  for field in ('reserved_units','bound_authorizations','priority_pins','overlap_links'):
   y=deepcopy(x);y[field].pop()
   with self.subTest(field=field),self.assertRaises(jr.ReconciliationError):self.replay(self.c,self.p,y)
 def test_earlier_admission_not_later_verification(self):
  p,_,selected=orc.selected_from_pin(self.p[0]);self.assertEqual(len(selected),1)
  p,_,selected=orc.selected_from_pin(self.p[1]);e=jr.exact_json(self.c[1]['wire'])['entries'][0];s=selected[e['effectDigest']];self.assertEqual((s['admittedFrom'],s['verificationTimes']),(45,[90]))
 def test_full_expansion_coverage_receipt_replay(self):
  with tempfile.TemporaryDirectory() as t:b,c,p,v=fixture(Path(t),('native-opening','native-successor'))
  self.assertEqual(len(v),44);ids=[e['valuationDigest'] for x in c for e in jr.exact_json(x['wire'])['entries']];a=ids[0];last=ids[-1];order=ids[1:-1]+[last,a]
  x=simulate(c,p,v,order,[42]);r=orc.verify_overlap(c,p,retained(v),x);self.assertEqual((r['movements'],r['totalMinor']),(44,13200))

class MixedOpeningBudgetReference(unittest.TestCase):
 def test_full_mixed_opening_budget_and_out_of_order_replay(self):
  # The earlier offline test covered 43 expansion rows only. Include the six
  # incumbent-format records and two actual marginal fixtures that pushed the
  # native opening census past the 64 KiB single-fact hash limit.
  # Incumbent values below are deliberately synthetic, not actual frozen
  # evaluator runs. Retain their genuine insertion-ordered wire format.
  actors=['github:18446744073709551614','github:18446744073709551615']
  positive={};descriptors=[]
  for i,amount in enumerate((300,2000,2730,300,300,300)):
   h=lambda field:jr.digest(['mixed opening incumbent',i,field])
   efficiency=i==0;purpose='e02:checking-efficiency' if efficiency else 'mathematical:verified-impact'
   work=('e02:' if efficiency else 'mathematical:')+h('work');pd=jr.digest(['fixture incumbent policy',efficiency]);band={300:'substantive',2000:'major',2730:'exceptional'}[amount]
   val={'policyId':'lts-contribution-scoring-automated' if efficiency else 'lts-mathematical-valuation',
        'policyRevision':'fixture-incumbent-1','policyDigest':pd,'evidenceDigest':h('evidence'),
        'ruleId':'E02-matched-cpu-v1' if efficiency else 'mathematical-verified-units-v1',
        'workId':work,'purposeId':purpose,'band':band,'amountMinor':amount,
        'allocations':[{'beneficiaryId':a,'entitlementId':jr.hash_text(json.dumps([work,purpose,a],separators=(',',':'))),'minor':amount//2} for a in actors]}
   raw=json.dumps(val,separators=(',',':'));vd=jr.hash_text(raw);ad=h('accounting')
   positive[vd]={'valuation':val,'accountingDigest':ad,'payload':raw}
   descriptors.append({'workId':work,'purposeId':purpose,'valuationDigest':vd,'accountingDigest':ad,'policyDigest':pd,'effectDigest':h('effect'),
    'units':[h('unit')],'sourceDigest':h('source'),'artifactDigest':h('artifact'),'claimDigest':h('claim'),
    'targetId':'fixture-interval-cover','actorId':actors[0],'ordinal':30+i,'verificationDigest':h('verification')})
  with tempfile.TemporaryDirectory() as t:
   root=Path(t);f=root/'mixed-incumbents.json';f.write_text(jr.canonical({'descriptors':descriptors,'expansionCutDigest':jr.digest('synthetic opening')}))
   inc=cli('tests/fixtures/recognition-unified-cut-fixture.mjs',f)
   marginal=cli('tests/fixtures/recognition-marginal-journal-fixture.mjs','[800,900,800,600]',jr.digest('synthetic opening'))
   m=marginal['marginal'];mv=ur.marginal(m)
   self.assertEqual(sorted(r['valuation']['amountMinor'] for r in mv.values()),[300,700])
   other=jr.exact_json(inc['wire'])['entries']+jr.exact_json(marginal['unified']['wire'])['entries'];self.assertEqual(len(other),8)
   b,c,p,v=fixture(root,('native-opening','native-successor'),other,m['digest']);positive.update(v);positive.update(mv)
  opening=jr.exact_json(c[0]['wire'])['entries'];successor=jr.exact_json(c[1]['wire'])['entries'];self.assertEqual((len(opening),len(successor)),(51,1))
  census=jr.canonical(['lts.overlap.census.v1',p[0]['digest'],opening]);size=len(census.encode())
  self.assertGreater(size,65536);self.assertLessEqual(len(c[0]['wire'].encode()),2097152)
  self.assertEqual(jr.hash_text(census),jr.exact_json(c[0]['wire'])['censusDigest'])
  exp=next(e['valuationDigest'] for e in opening if e['purposeId']==orc.EXP)
  late_marg=next(d for d,r in mv.items() if r['valuation']['amountMinor']==700)
  late={exp,late_marg};first=[e['valuationDigest'] for e in opening if e['valuationDigest'] not in late];second=first+[successor[0]['valuationDigest']];last=second+[exp,late_marg]
  retained_values=retained(positive)
  for cuts,pins,order,counts,n,total in ((c[:1],p[:1],first,[],49,18830),(c,p,second,[49],50,19130),(c,p,last,[49],52,20130)):
   with self.subTest(movements=n):
    selected={e['valuationDigest'] for cut in cuts for e in jr.exact_json(cut['wire'])['entries']}
    audit=orc.verify_overlap(cuts,pins,{d:retained_values[d] for d in selected},simulate(cuts,pins,positive,order,counts),m)
    self.assertEqual((audit['movements'],audit['totalMinor'],audit['pending'],audit['earned']),(n,total,len(selected)-n,False))
  print(f'Mixed opening reference: {size} census bytes, 51 opening reservations, 49 -> 50 -> 52 simulated movements; 201.30 hypothetical points.',flush=True)

if __name__=='__main__':unittest.main(verbosity=2)
