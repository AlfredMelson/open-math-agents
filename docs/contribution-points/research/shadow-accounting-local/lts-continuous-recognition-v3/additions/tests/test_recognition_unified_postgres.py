"""Actual PostgreSQL 16 qualification of optional 049; no network, no production."""
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from pathlib import Path
import hashlib, importlib.util, json, os, shutil, subprocess, sys, tempfile, time, unittest
ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/'scripts'/p) for p in ('recognition-accounting','recognition-expansion','recognition-publication')]
import journal_reconcile as jr
import unified_reconcile as ur
from shadow_publication import ShadowDatabase,ShadowPublication,WRITER,quote,TOOLS
from native_publication import verify_native_admission_audit
CUSTODIAN='lts_recognition_shadow_custodian'; SCORER=WRITER+'_scorer'; ACCOUNTING=WRITER+'_accounting'; RUNNER=WRITER+'_runner'
EXPIRY='2099-01-01T00:00:00Z'; MIG=ROOT/'supabase/pending-review'

def call(db,role,func,args):
    with tempfile.NamedTemporaryFile(mode='w',suffix='.sql',dir=db.path,delete=False) as f:
        f.write(f"begin; set local role {role}; set local {WRITER}.mode='shadow';\nselect {WRITER}.{func}({','.join(quote(a) for a in args)});\ncommit;\n");p=Path(f.name)
    try:return db.psql('-f',p,timeout=90)
    finally:p.unlink(missing_ok=True)
def cli(node,name,*args):
    return json.loads(subprocess.run([str(node),str(ROOT/name),*map(str,args)],cwd=ROOT,env={'PATH':os.defpath},check=True,capture_output=True,text=True,timeout=90).stdout)
def repack(doc):
    wire=jr.canonical(doc);return {'wire':wire,'digest':jr.hash_text(wire)}
def export(db):
    query=f"""select jsonb_build_object('movements',coalesce((select jsonb_agg(to_jsonb(m)||jsonb_build_object('payload',v.payload,'scorer_previous',v.previous_movement_digest,'authorization',to_jsonb(a)) order by m.sequence) from {WRITER}.movements m join {WRITER}.valuations v on v.digest=m.valuation_digest join {WRITER}.authorizations a on a.id=m.authorization_id),'[]'::jsonb),
    'outbox',coalesce((select jsonb_agg(to_jsonb(o)) from lts_recognition_projection.outbox o),'[]'::jsonb),
    'origins',coalesce((select jsonb_agg(to_jsonb(o)) from {WRITER}.unified_origins o),'[]'::jsonb),
    'units',coalesce((select jsonb_agg(to_jsonb(u)) from {WRITER}.unified_origin_units u),'[]'::jsonb),
    'activity',coalesce((select jsonb_agg(to_jsonb(a)) from lts_recognition_projection.beneficiary_activity a),'[]'::jsonb),
    'totals',coalesce((select jsonb_agg(to_jsonb(t)) from lts_recognition_projection.beneficiary_totals t),'[]'::jsonb))"""
    return json.loads(db.psql('-c',query))
class UnifiedPostgres(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        pg=os.environ.get('CPV1_PG_BINDIR');node=shutil.which('node')
        if not pg or not node or os.getuid()==0:raise RuntimeError('NOT RUN: normal account and existing PostgreSQL 16 / Node 22 required')
        cls.pg=Path(pg);cls.node=Path(node)
        if not subprocess.run([cls.pg/'postgres','--version'],capture_output=True,check=True,text=True).stdout.startswith('postgres (PostgreSQL) 16.'):raise RuntimeError('PostgreSQL 16 required')
    def fresh(self):
        root=Path(self.enterContext(tempfile.TemporaryDirectory(prefix='u-pg-',dir=os.environ.get('LTS_EXPANSION_PG_SCRATCH','/tmp'))));p=root/'db';p.mkdir(mode=0o700)
        db=self.enterContext(ShadowDatabase(self.pg,p,strict_semantic=True).running())
        for name in ('046_recognition_expansion_journal_shadow.sql','049_recognition_unified_cut_shadow.sql'):
            db.psql('-c',f"set {WRITER}.mode='shadow'",'-f',MIG/name,timeout=90)
        db.call(CUSTODIAN,'lts_recognition_shadow_control','set_paused',(False,))
        return root,db
    def expansion(self,root,db,mode):
        prior=root/'prior.json';prior.write_text('[]');audit_path=root/'admission.json'
        bundle=cli(self.node,'tests/fixtures/recognition-expansion-journal.mjs',mode,prior,audit_path)
        verified=jr.verify_bundle(bundle);wire=jr.exact_json(bundle['wire']);p=verified['policy']
        if mode=='native':verify_native_admission_audit(bundle,verified,json.loads(audit_path.read_text()))
        self.assertEqual(call(db,CUSTODIAN,'register_expansion_policy',(wire['policyWire'],wire['registryWire'],jr.canonical(wire['approval']),jr.fact(wire['approval'],'expansion-calibration'))),jr.digest(p))
        c=jr.coverage_input();self.assertGreater(int(call(db,CUSTODIAN,'activate_expansion_cut',(bundle['wire'],bundle['digest'],c['wire'],c['digest']))),0)
        return bundle,verified,wire
    def stage(self,db,payload,digest,account):
        self.assertEqual(json.loads(call(db,SCORER,'record_valuation',(payload,digest,None)))['status'],'valuation_recorded')
        return {'payload':payload,'accountingDigest':account}
    def authorize(self,db,entry,event,expiry=EXPIRY,account=None):
        return json.loads(db.call(ACCOUNTING,WRITER,'authorize_shadow',(event,entry['valuationDigest'],account or entry['accountingDigest'],'complete','clear',None,expiry)))
    def apply(self,db,event):return json.loads(db.call(RUNNER,WRITER,'apply_shadow',(event,)))
    def activate(self,db,bundle,role=CUSTODIAN):return call(db,role,'activate_unified_cut',(bundle['wire'],bundle['digest']))
    def seal(self,root,db,descriptors,bundle):
        f=root/'descriptors.json';f.write_text(jr.canonical({'descriptors':descriptors,'expansionCutDigest':bundle['digest']}))
        return cli(self.node,'tests/fixtures/recognition-unified-cut-fixture.mjs',f)
    def descriptor(self,v,digest,account,source,achievement,units,artifact,claim,target,actor,ordinal,verdict):
        return {'workId':v['workId'],'purposeId':v['purposeId'],'valuationDigest':digest,'accountingDigest':account,'policyDigest':v['policyDigest'],
                'effectDigest':achievement,'units':sorted(units),'sourceDigest':source,'artifactDigest':artifact,'claimDigest':claim,'targetId':target,'actorId':actor,'ordinal':ordinal,'verificationDigest':verdict}
    def stage_expansion(self,db,verified,wire):
        ds=[];expected={};packets={r['receiptDigest']:r['packet'] for r in wire['packets']}
        for e in verified['entries'].values():
            v=e['valuation'];p=packets[e['receiptDigest']];o=p['outcome']['body'];d=e['valuationDigest'];a=e['accountingReceiptDigest']
            expected[d]=self.stage(db,jr.canonical(v),d,a)
            ds.append(self.descriptor(v,d,a,jr.fact(p['outcome'],'expansion-outcome'),v['achievementDigest'],v['newUnits'],o['candidateArtifactDigest'],o['claimDigest'],e['targetId'],o['observedActors'][0],o['eventOrdinal'],o['verificationDigest']))
        return ds,expected
    def complete(self,db,cut,expected,*,contention=False):
        entries=jr.exact_json(cut['wire'])['entries']; events={e['valuationDigest']:'fixture:unified-'+e['valuationDigest'] for e in entries}
        for e in entries:self.assertEqual(self.authorize(db,e,events[e['valuationDigest']])['status'],'authorization_recorded')
        # Explicit contention proof: all three families queue on the common
        # transaction lock while an independent disposable connection holds it.
        if contention:
            first=[next(e for e in entries if e['purposeId']==purpose) for purpose in ('e02:checking-efficiency','mathematical:verified-impact','expanded-recognition-shadow')]
            with ThreadPoolExecutor(max_workers=5) as pool:
                holder=pool.submit(db.psql,'-c','begin; select pg_advisory_xact_lock(270320,2); select pg_sleep(4); commit;')
                deadline=time.monotonic()+3
                def lock_count(granted):return int(db.psql('-c',f"select count(*) from pg_locks where locktype='advisory' and classid=270320 and objid=2 and objsubid=2 and granted is {'true' if granted else 'false'}"))
                while lock_count(True)<1 and time.monotonic()<deadline:time.sleep(.03)
                self.assertGreaterEqual(lock_count(True),1,'contention holder not observed')
                fs=[pool.submit(self.apply,db,events[e['valuationDigest']]) for e in first];waiters=0;deadline=time.monotonic()+3
                while time.monotonic()<deadline and waiters<2:
                    waiters=max(waiters,lock_count(False));time.sleep(.04)
                holder.result();self.assertGreaterEqual(waiters,2,'mixed-family simultaneous SQL waiters not observed')
                for f in fs:self.assertEqual(f.result()['status'],'hypothetical_recorded')
            rest=[e for e in entries if e not in first]
        else:rest=entries
        with ThreadPoolExecutor(max_workers=4) as pool:
            for outcome in pool.map(lambda e:self.apply(db,events[e['valuationDigest']]),rest):
                self.assertEqual(outcome['status'],'hypothetical_recorded');self.assertFalse(outcome['earned'])
        for e in entries:self.assertEqual(self.apply(db,events[e['valuationDigest']])['status'],'exact_replay')
        result=json.loads(db.call('lts_recognition_projector','lts_recognition_projection','apply_batch',(500,)));self.assertEqual(result['projected'],len(entries));self.assertFalse(result['earned'])
        x=export(db);return ur.verify_mixed(cut,expected,x)
    def test_actual_51_originals_concurrent_and_reconciled(self):
        root,db=self.fresh()
        bench=cli(self.node,'scripts/recognition-integration/evidence.mjs',root/'e02.sqlite')
        math=cli(self.node,'tests/fixtures/recognition-mathematical-lifecycle.mjs',root/'math.sqlite','--native')
        pub=ShadowPublication(db,jr.digest(['unified fixture manifest']),bench['actorIds'],semantic_frontier_digest=bench['frontierDigest'],semantic_frontier_wire=bench['frontierWire'],mathematical_policies=math['policies'])
        bundle,verified,wire=self.expansion(root,db,'native');descriptors,expected=self.stage_expansion(db,verified,wire)
        for w in bench['writes']:
            b=w.get('semanticBinding')
            if not b:continue
            v=json.loads(w['payload']);d=w['digest'];a=b['accountingDigest'];src=b['sourceBody'];expected[d]=self.stage(db,w['payload'],d,a)
            pub.bind_effect(d,src,source_digest=b['sourceDigest'],identity_digest=b['identityDigest'],accounting_issuer=b['accountingIssuer'],accounting_digest=a,scope_digest=b['scopeDigest'],frontier_digest=b['frontierDigest'])
            achievement=jr.digest(['fixture-e02-transition',src['baselineArtifactSha256'],src['candidateArtifactSha256']]);units=[jr.digest(['fixture-e02-capability',achievement])]
            descriptors.append(self.descriptor(v,d,a,b['sourceDigest'],achievement,units,src['candidateArtifactSha256'],src['workloadSha256'],src['targetId'],bench['actorIds'][0],41,b['sourceDigest']))
        pub.activate_general_mathematical_cut(math['cutWire'],math['cutDigest'],math['achievementsWire'],math['achievementsDigest'])
        observed={o['workId']:o['outcome'] for o in math['sourceObservations']}
        for w in math['writes']:
            b=w['binding'];v=json.loads(w['payload']);d=w['digest'];a=b['accountingDigest'];dec=json.loads(b['decisionWire']);comp=json.loads(w['comparisonWire']);o=observed[v['workId']]
            self.assertEqual(o['ordinal'],dec['ordinal']);expected[d]=self.stage(db,w['payload'],d,a)
            pub.bind_mathematical_effect(d,b['decisionDigest'],a,b['accountingIssuer'],math['cutDigest'])
            descriptors.append(self.descriptor(v,d,a,b['decisionDigest'],b['achievementDigest'],set(comp[5])-set(comp[4]),o['artifactDigest'],o['statementDigest'],dec['targetId'],math['actorIds'][0],dec['ordinal'],o['verificationDigest']))
        self.assertEqual(len(expected),51);cut=self.seal(root,db,descriptors,bundle);self.assertEqual(cut['entryCount'],51)
        changed=jr.exact_json(cut['wire']);e02=next(r for r in changed['entries'] if r['purposeId']=='e02:checking-efficiency');exp=next(r for r in changed['entries'] if r['purposeId']=='expanded-recognition-shadow');e02['units']=exp['units']
        with self.assertRaises(subprocess.CalledProcessError) as overlap:
            self.activate(db,repack(changed))
        self.assertIn('unified E02 effect or admission changed', overlap.exception.stderr)
        self.assertEqual(len(export(db)['movements']),0)
        self.assertEqual(self.activate(db,cut),'t');self.assertEqual(self.activate(db,cut),'f')
        result=self.complete(db,cut,expected,contention=True);self.assertEqual(result['movements'],51);self.assertEqual(result['totalMinor'],19430);self.assertEqual(set(result['balances'].values()),{9715});print('Mixed actual:',json.dumps(result,sort_keys=True),flush=True)
    def expansion_single(self):
        root,db=self.fresh();bundle,verified,wire=self.expansion(root,db,'first');ds,expected=self.stage_expansion(db,verified,wire);cut=self.seal(root,db,ds,bundle);return root,db,bundle,ds,expected,cut
    def test_cut_binding_and_no_admission_or_role_bypass(self):
        root,db,bundle,ds,expected,cut=self.expansion_single();e=jr.exact_json(cut['wire'])['entries'][0]
        with self.assertRaises(subprocess.CalledProcessError):self.authorize(db,e,'fixture:before-cut')
        for role in (SCORER,ACCOUNTING,RUNNER):
            with self.assertRaises(subprocess.CalledProcessError):self.activate(db,cut,role)
        for field in ('admittedFrom','artifactDigest','claimDigest','policyDigest'):
            doc=jr.exact_json(cut['wire']);s=doc['entries'][0]['selection'];s[field]=s[field]+1 if field=='admittedFrom' else '0'*64
            if field=='admittedFrom':s['admittedThrough']+=1
            with self.assertRaises(subprocess.CalledProcessError) as rejected:
                self.activate(db,repack(doc))
            expected_reason = ('unified exact admission required' if field == 'policyDigest'
                               else 'unified expansion admission or effect changed')
            self.assertIn(expected_reason, rejected.exception.stderr, field)
        self.assertEqual(len(export(db)['movements']),0);self.assertEqual(self.activate(db,cut),'t')
        with self.assertRaises(subprocess.CalledProcessError):self.authorize(db,e,'fixture:wrong-receipt',account='0'*64)
        self.assertEqual(self.authorize(db,e,'fixture:live')['status'],'authorization_recorded')
        self.assertEqual(db.call(CUSTODIAN,WRITER,'withdraw_unified_cut',(cut['digest'],)),'t')
        with self.assertRaises(subprocess.CalledProcessError):self.apply(db,'fixture:live')
        with self.assertRaises(subprocess.CalledProcessError):self.activate(db,cut)
        self.assertEqual(len(export(db)['outbox']),0)
    def test_commit_rollback_and_concurrent_exact_retry(self):
        root,db,bundle,ds,expected,cut=self.expansion_single();e=jr.exact_json(cut['wire'])['entries'][0];self.activate(db,cut);self.authorize(db,e,'fixture:retry')
        before=export(db)
        db.psql('-c',f"begin; set local role {RUNNER}; set local {WRITER}.mode='shadow'; select {WRITER}.apply_shadow('fixture:retry'); rollback;")
        self.assertEqual(export(db),before)
        with ThreadPoolExecutor(max_workers=3) as pool:out=list(pool.map(lambda _:self.apply(db,'fixture:retry'),range(3)))
        self.assertEqual(sorted(x['status'] for x in out),['exact_replay','exact_replay','hypothetical_recorded']);self.assertEqual(len({x['movementDigest'] for x in out}),1)
        db.call('lts_recognition_projector','lts_recognition_projection','apply_batch',(500,));self.assertEqual(ur.verify_mixed(cut,expected,export(db))['movements'],1)
    def test_marginal_shortening_two_increments_post_to_same_journal(self):
        root,db=self.fresh();bundle,verified,wire=self.expansion(root,db,'empty');self.assertEqual(len(verified['entries']),0)
        result=cli(self.node,'tests/fixtures/recognition-marginal-journal-fixture.mjs','[800,900,800,600]',bundle['digest']);m=result['marginal'];u=result['unified'];positive=ur.marginal(m)
        self.assertEqual(sorted(r['valuation']['amountMinor'] for r in positive.values()),[300,700]);self.assertEqual(u['entryCount'],2)
        doc=jr.exact_json(m['wire']);self.assertEqual([r['marginalMinor'] for r in doc['rows']],[300,0,0,700])
        for field in ('marginalMinor','bestChars','cumulativeMinor'):
            tampered=deepcopy(doc);tampered['rows'][0][field]+=1;b=repack(tampered)
            with self.assertRaises(subprocess.CalledProcessError):call(db,CUSTODIAN,'activate_marginal_cut',(b['wire'],b['digest']))
        self.assertEqual(call(db,CUSTODIAN,'activate_marginal_cut',(m['wire'],m['digest'])),'t')
        expected={d:self.stage(db,jr.canonical(r['valuation']),d,r['accountingDigest']) for d,r in positive.items()}
        self.assertEqual(self.activate(db,u),'t');audit=self.complete(db,u,expected);self.assertEqual(audit['movements'],2);self.assertEqual(audit['totalMinor'],1000);self.assertEqual(audit['balances'],{'github:101':500,'github:202':500});print('Marginal actual:',json.dumps(audit,sort_keys=True),flush=True)
    def test_unmapped_valuation_cannot_settle_and_checkpoint_changes(self):
        root,db,bundle,ds,expected,cut=self.expansion_single();e=jr.exact_json(cut['wire'])['entries'][0];self.activate(db,cut)
        before=db.psql('-c',f"set {WRITER}.mode='shadow'; select {WRITER}.strict_journal_digest()")
        # 029 remains fenced even though admitted automated writers share the gate.
        with self.assertRaises(subprocess.CalledProcessError):db.psql('-c',f"set {WRITER}.mode='shadow'; insert into contribution_points_v1.events(id,work_id,basis,kind,command,acknowledgment) values('fixture:x','fixture:x','fixture:x','capture','{{}}','{{}}')")
        self.authorize(db,e,'fixture:checkpoint');self.apply(db,'fixture:checkpoint');after=db.psql('-c',f"set {WRITER}.mode='shadow'; select {WRITER}.strict_journal_digest()")
        self.assertNotEqual(json.loads(before)['journalDigest'],json.loads(after)['journalDigest'])
        for role in (SCORER,ACCOUNTING,RUNNER):
            self.assertEqual(db.psql('-c',f"select has_table_privilege('{role}','{WRITER}.unified_origins','INSERT')"),'f')
            self.assertEqual(db.psql('-c',f"select has_function_privilege('{role}','{WRITER}.record_valuation_before_marginal(text,text,text)','EXECUTE')"),'f')
class Result(unittest.TextTestResult):
    def addError(self,test,err):
        super().addError(test,err)
        if isinstance(err[1],subprocess.CalledProcessError):self.stream.writeln((err[1].stderr or '')[-8000:])
if __name__=='__main__':unittest.main(testRunner=unittest.TextTestRunner(verbosity=2,resultclass=Result))
