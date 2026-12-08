"""Mandatory PostgreSQL 16 rotation tests; exact frozen journal plus 046/049/050."""
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import json,subprocess,sys,unittest
from pathlib import Path
import test_recognition_unified_postgres as old
import journal_reconcile as jr
import rotating_reconcile as rr
from shadow_publication import ShadowPublication,OWNER,DATABASE
WRITER=old.WRITER;CUSTODIAN=old.CUSTODIAN;SCORER=old.SCORER;ACCOUNTING=old.ACCOUNTING;RUNNER=old.RUNNER;EXPIRY=old.EXPIRY

def export(db):
    x=old.export(db)
    x['rotation_links']=json.loads(db.psql('-c',f"select coalesce(jsonb_agg(to_jsonb(r)),'[]'::jsonb) from {WRITER}.unified_rotations r"))
    x['active_cut']=json.loads(db.psql('-c',f"select coalesce(to_jsonb(active_cut),'null'::jsonb) from {WRITER}.unified_state where singleton"))
    return x

class RotatingPostgres(unittest.TestCase):
    setUpClass=classmethod(old.UnifiedPostgres.setUpClass.__func__)
    descriptor=old.UnifiedPostgres.descriptor;seal=old.UnifiedPostgres.seal
    activate=old.UnifiedPostgres.activate;apply=old.UnifiedPostgres.apply
    expansion=old.UnifiedPostgres.expansion;stage=old.UnifiedPostgres.stage;stage_expansion=old.UnifiedPostgres.stage_expansion
    authorize=old.UnifiedPostgres.authorize
    def fresh(self):
        root,db=old.UnifiedPostgres.fresh(self)
        db.psql('-c',f"set {WRITER}.mode='shadow'",'-f',old.MIG/'050_recognition_rotating_cut_shadow.sql',timeout=90)
        return root,db
    def begin(self,db,cut,role=CUSTODIAN):return old.call(db,role,'begin_unified_rotation',(cut['digest'],))
    def project(self,db):
        a=json.loads(db.call('lts_recognition_projector','lts_recognition_projection','apply_batch',(500,)))
        self.assertEqual(a['status'],'ok');self.assertFalse(a['earned']);return a
    def one(self):
        root,db=self.fresh();b,v,w=self.expansion(root,db,'first');ds,expected=self.stage_expansion(db,v,w);cut=self.seal(root,db,ds,b)
        self.assertEqual(self.activate(db,cut),'t');return root,db,b,v,cut,expected
    def post(self,db,cut,expected,*,project=True):
        rows=jr.exact_json(cut['wire'])['entries'];out={}
        for row in rows:
            vd=row['valuationDigest'];parent=expected[vd].get('predecessor');event='fixture:rotation-'+vd
            a=json.loads(db.call(ACCOUNTING,WRITER,'authorize_shadow',(event,vd,row['accountingDigest'],'complete','clear',parent,EXPIRY)))
            self.assertEqual(a['status'],'authorization_recorded');m=self.apply(db,event);self.assertEqual(m['status'],'hypothetical_recorded');self.assertFalse(m['earned']);out[vd]=m['movementDigest']
            self.assertEqual(self.apply(db,event)['status'],'exact_replay')
        if project:self.assertEqual(self.project(db)['projected'],len(rows))
        return out
    def prior(self,db,expected,*,except_work=None):
        x=export(db);heads={r['work_id']:r for r in sorted(x['movements'],key=lambda r:r['sequence'])}
        # Derive prior expansion rows from separately retained scorer inputs.
        inc=json.loads(old.call(db,CUSTODIAN,'rotation_incumbents',()))
        units={}
        for u in x['units']:units.setdefault(u['achievement_digest'],[]).append(u['unit_digest'])
        original={r['movement_digest']:r for r in x['origins']}
        for item in inc:
            o=original[item['sourceId']]
            self.assertEqual(item['prior'],{'workId':o['work_id'],'achievementDigest':o['achievement_digest'],'newUnits':sorted(units[o['achievement_digest']]),'basisDigest':jr.digest(['lts.unified.incumbent-basis.v1',o['valuation_digest']])})
        prior=[item['prior'] for item in inc]
        for work,r in heads.items():
            if r['purpose_id']!='expanded-recognition-shadow' or work==except_work:continue
            self.assertEqual(r['payload'],expected[r['valuation_digest']]['payload']);prior.append(jr.prior_for(jr.exact_json(r['payload'])))
        return sorted(prior,key=lambda r:r['workId']),inc
    def next_bundle(self,root,mode,prior):
        path=root/'rotation-prior.json';path.write_text(jr.canonical(prior));return old.cli(self.node,'tests/fixtures/recognition-rotation-journal.mjs',mode,path)
    def activate_exp(self,db,b,coverage):
        return int(old.call(db,CUSTODIAN,'activate_expansion_cut',(b['wire'],b['digest'],coverage['wire'],coverage['digest'])))
    def successor(self,root,db,b,coverage,*,parent=None):
        self.assertGreater(self.activate_exp(db,b,coverage),0);verified=jr.verify_bundle(b);wire=jr.exact_json(b['wire']);packets={r['receiptDigest']:r['packet'] for r in wire['packets']}
        ds=[];expected={}
        for e in verified['entries'].values():
            v=e['valuation'];p=packets[e['receiptDigest']];o=p['outcome']['body'];d=e['valuationDigest'];a=e['accountingReceiptDigest'];raw=jr.canonical(v)
            result=json.loads(old.call(db,SCORER,'record_valuation',(raw,d,parent)));self.assertEqual(result['status'],'valuation_recorded')
            expected[d]={'payload':raw,'accountingDigest':a,'predecessor':parent}
            ds.append(self.descriptor(v,d,a,jr.fact(p['outcome'],'expansion-outcome'),v['achievementDigest'],v['newUnits'],o['candidateArtifactDigest'],o['claimDigest'],e['targetId'],o['observedActors'][0],o['eventOrdinal'],o['verificationDigest']))
        if ds:cut=self.seal(root,db,ds,b)
        else:
            # External independent custody explicitly pins the verified held-only census.
            cut=old.repack({'schema':'lts.recognition.unified-cut.v1','mode':'synthetic-shadow-only','expansionCutDigest':b['digest'],'marginalCutDigest':None,'censusDigest':jr.digest(['fixture held-only census',b['digest']]),'entries':[],'earned':False})
        self.assertEqual(self.activate(db,cut),'t');self.assertEqual(self.activate(db,cut),'f');return cut,expected
    def test_drained_rotation_and_distinct_new_original(self):
        root,db,b,v,first,expected=self.one();e=jr.exact_json(first['wire'])['entries'][0]
        with self.assertRaises(subprocess.CalledProcessError) as pending:self.begin(db,first)
        self.assertIn('rotation requires all selected valuations drained',pending.exception.stderr)
        self.assertEqual(self.authorize(db,e,'fixture:unused-old-auth')['status'],'authorization_recorded')
        self.post(db,first,expected,project=False)
        with self.assertRaises(subprocess.CalledProcessError) as unprojected:self.begin(db,first)
        self.assertIn('rotation requires complete projected shadow census',unprojected.exception.stderr)
        self.project(db)
        before_begin=export(db)
        db.psql('-c',f"begin; set local role {CUSTODIAN}; set local {WRITER}.mode='shadow'; select {WRITER}.begin_unified_rotation('{first['digest']}'); rollback;")
        self.assertEqual(export(db),before_begin);self.assertEqual(self.begin(db,first),'t')
        before=export(db);self.assertIsNone(before['active_cut']);self.assertNotEqual(self.apply(db,'fixture:unused-old-auth')['status'],'hypothetical_recorded')
        with self.assertRaises(subprocess.CalledProcessError):self.authorize(db,e,'fixture:old-after-rotation')
        prior,inc=self.prior(db,expected);b2=self.next_bundle(root,'second',prior);cover=jr.coverage_input(incumbents=inc)
        generation=self.activate_exp(db,b2,cover);self.assertEqual(self.activate_exp(db,b2,cover),generation)
        second,more=self.successor(root,db,b2,cover);expected.update(more);self.post(db,second,more)
        self.assertEqual(rr.verify_rotating([first,second],expected,export(db))['totalMinor'],600)
        with self.assertRaises(subprocess.CalledProcessError):self.activate(db,first)
        # Old exact committed retries remain idempotent without reopening the cut.
        self.assertEqual(self.apply(db,'fixture:rotation-'+e['valuationDigest'])['status'],'exact_replay')
        self.assertEqual(len(export(db)['outbox']),2)
        self.assertEqual(self.begin(db,second),'t');prior,inc=self.prior(db,expected);b3=self.next_bundle(root,'third',prior)
        third,latest=self.successor(root,db,b3,jr.coverage_input(incumbents=inc));expected.update(latest);self.post(db,third,latest)
        self.assertEqual(rr.verify_rotating([first,second,third],expected,export(db))['totalMinor'],900)
    def test_prior_coverage_and_late_alias_held_empty_successor(self):
        root,db,b,v,first,expected=self.one();self.post(db,first,expected);self.begin(db,first)
        before=export(db);alias=self.next_bundle(root,'late-alias',[])
        with self.assertRaises(subprocess.CalledProcessError) as omitted:self.activate_exp(db,alias,jr.coverage_input())
        self.assertIn('rotation prior inventory differs',omitted.exception.stderr);self.assertEqual(export(db),before)
        prior,inc=self.prior(db,expected);lawful=self.next_bundle(root,'late-alias',prior);self.assertEqual(len(jr.verify_bundle(lawful)['entries']),0)
        second,more=self.successor(root,db,lawful,jr.coverage_input(incumbents=inc));self.assertEqual(more,{})
        a=rr.verify_rotating([first,second],expected,export(db));self.assertEqual((a['origins'],a['movements'],a['totalMinor']),(1,1,300))
    def test_exact_ownership_correction_preserves_origin_and_priority(self):
        root,db,b,v,first,expected=self.one();moves=self.post(db,first,expected);vd=next(iter(moves));parent=moves[vd];work=jr.exact_json(expected[vd]['payload'])['workId']
        self.begin(db,first);prior,inc=self.prior(db,expected,except_work=work);b2=self.next_bundle(root,'correction',prior)
        with self.assertRaises(subprocess.CalledProcessError):self.activate_exp(db,b2,jr.coverage_input(incumbents=inc))
        cover=jr.coverage_input(incumbents=inc,corrections=[{'workId':work,'previousMovementDigest':parent}]);second,more=self.successor(root,db,b2,cover,parent=parent)
        expected.update(more);self.post(db,second,more);x=export(db);a=rr.verify_rotating([first,second],expected,x)
        self.assertEqual((a['origins'],a['movements'],a['totalMinor'],a['balances']),(1,2,300,{'github:101':300}))
        self.assertEqual(x['origins'][0]['movement_digest'],parent);self.assertEqual(len(x['outbox']),2)
    def test_existing_math_and_efficiency_are_carried_into_new_expansion_cut(self):
        root,db=self.fresh();bench=old.cli(self.node,'scripts/recognition-integration/evidence.mjs',root/'e02.sqlite');math=old.cli(self.node,'tests/fixtures/recognition-mathematical-lifecycle.mjs',root/'math.sqlite','--native')
        pub=ShadowPublication(db,jr.digest(['rotation mixed fixture']),sorted(set(bench['actorIds']+math['actorIds']+['github:101','github:202'])),semantic_frontier_digest=bench['frontierDigest'],semantic_frontier_wire=bench['frontierWire'],mathematical_policies=math['policies'])
        b,v,w=self.expansion(root,db,'first');ds,expected=self.stage_expansion(db,v,w)
        for write in bench['writes']:
            binding=write.get('semanticBinding')
            if not binding:continue
            val=json.loads(write['payload']);d=write['digest'];a=binding['accountingDigest'];src=binding['sourceBody'];expected[d]=self.stage(db,write['payload'],d,a)
            pub.bind_effect(d,src,source_digest=binding['sourceDigest'],identity_digest=binding['identityDigest'],accounting_issuer=binding['accountingIssuer'],accounting_digest=a,scope_digest=binding['scopeDigest'],frontier_digest=binding['frontierDigest'])
            ach=jr.digest(['fixture-e02-transition',src['baselineArtifactSha256'],src['candidateArtifactSha256']]);ds.append(self.descriptor(val,d,a,binding['sourceDigest'],ach,[jr.digest(['fixture-e02-capability',ach])],src['candidateArtifactSha256'],src['workloadSha256'],src['targetId'],bench['actorIds'][0],41,binding['sourceDigest']))
        pub.activate_general_mathematical_cut(math['cutWire'],math['cutDigest'],math['achievementsWire'],math['achievementsDigest'])
        observed={o['workId']:o['outcome'] for o in math['sourceObservations']}
        for write in math['writes']:
            binding=write['binding'];val=json.loads(write['payload']);d=write['digest'];a=binding['accountingDigest'];dec=json.loads(binding['decisionWire']);comp=json.loads(write['comparisonWire']);o=observed[val['workId']]
            expected[d]=self.stage(db,write['payload'],d,a);pub.bind_mathematical_effect(d,binding['decisionDigest'],a,binding['accountingIssuer'],math['cutDigest'])
            ds.append(self.descriptor(val,d,a,binding['decisionDigest'],binding['achievementDigest'],set(comp[5])-set(comp[4]),o['artifactDigest'],o['statementDigest'],dec['targetId'],math['actorIds'][0],dec['ordinal'],o['verificationDigest']))
        first=self.seal(root,db,ds,b);self.assertEqual(self.activate(db,first),'t');self.post(db,first,expected);self.begin(db,first)
        prior,inc=self.prior(db,expected);self.assertEqual(len(inc),6);b2=self.next_bundle(root,'second',prior)
        tampered=deepcopy(inc);tampered[0]['prior']['achievementDigest']='0'*64
        with self.assertRaises(subprocess.CalledProcessError) as invalid:self.activate_exp(db,b2,jr.coverage_input(incumbents=tampered))
        self.assertIn('rotation incumbent coverage differs',invalid.exception.stderr)
        second,more=self.successor(root,db,b2,jr.coverage_input(incumbents=inc));expected.update(more);self.post(db,second,more)
        audit=rr.verify_rotating([first,second],expected,export(db));self.assertEqual((audit['origins'],audit['movements'],audit['totalMinor']),(8,8,6530));print('Rotating mixed actual:',json.dumps(audit,sort_keys=True),flush=True)
    def test_only_one_rotation_can_open_and_legacy_remains_fenced(self):
        root,db,b,v,first,expected=self.one();self.post(db,first,expected)
        for role in (SCORER,ACCOUNTING,RUNNER):
            with self.assertRaises(subprocess.CalledProcessError):self.begin(db,first,role)
        def attempt(_):
            try:return self.begin(db,first)
            except subprocess.CalledProcessError as e:self.assertIn('rotation parent is not active',e.stderr);return 'held'
        with ThreadPoolExecutor(max_workers=2) as pool:out=list(pool.map(attempt,range(2)))
        self.assertEqual(sorted(out),['held','t']);self.assertEqual(len(export(db)['rotation_links']),1)
        for role in (SCORER,ACCOUNTING,RUNNER,CUSTODIAN):
            for f in ('activate_unified_cut_first(text,text)','activate_expansion_cut_before_rotation(text,text,text,text)'):
                self.assertEqual(db.psql('-c',f"select has_function_privilege('{role}','{WRITER}.{f}','EXECUTE')"),'f')
        with self.assertRaises(subprocess.CalledProcessError):db.psql('-c',f"set {WRITER}.mode='shadow'; insert into contribution_points_v1.events(id,work_id,basis,kind,command,acknowledgment) values('fixture:x','fixture:x','fixture:x','capture','{{}}','{{}}')")
    def test_rotated_backup_restore_checkpoint_and_tampered_link(self):
        root,db,b,v,first,expected=self.one();self.post(db,first,expected);self.begin(db,first)
        prior,inc=self.prior(db,expected);b2=self.next_bundle(root,'second',prior);second,more=self.successor(root,db,b2,jr.coverage_input(incumbents=inc));expected.update(more);self.post(db,second,more)
        before=rr.verify_rotating([first,second],expected,export(db));scope=jr.digest('rotation checkpoint scope');authority=jr.digest('rotation checkpoint authority')
        db.call('lts_recognition_snapshot_custodian','lts_recognition_delta','advance_epoch',(scope,1,authority));reconciler='lts_recognition_snapshot_reconciler'
        checkpoint=json.loads(db.call(reconciler,WRITER,'strict_restore_checkpoint',()));archive=root/'rotation.dump'
        db.invoke('pg_dump','-h',db.path,'-U',OWNER,'-Fc','-f',archive,DATABASE,timeout=90)
        rroot,restored=self.fresh();restored.invoke('pg_restore','-h',restored.path,'-U',OWNER,'--dbname','postgres','--exit-on-error','--clean','--if-exists','--create',archive,timeout=90)
        evidence=jr.digest('independent rotation checkpoint');restored.call(CUSTODIAN,WRITER,'quarantine_strict_restore',(jr.canonical(checkpoint),evidence))
        with self.assertRaises(subprocess.CalledProcessError):self.begin(restored,second)
        self.assertEqual(json.loads(restored.call(CUSTODIAN,WRITER,'resume_strict_restore',(evidence,)))['status'],'resumed')
        self.assertEqual(rr.verify_rotating([first,second],expected,export(restored)),before)
        fresh=json.loads(restored.call(reconciler,WRITER,'strict_restore_checkpoint',()));restored.call(CUSTODIAN,WRITER,'quarantine_strict_restore',(jr.canonical(fresh),evidence))
        restored.psql('-c',f"update {WRITER}.unified_rotations set opening_digest=repeat('0',64)")
        self.assertEqual(json.loads(restored.call(CUSTODIAN,WRITER,'resume_strict_restore',(evidence,)))['status'],'withdraw_checkpoint_mismatch')

if __name__=='__main__':unittest.main(testRunner=unittest.TextTestRunner(verbosity=2,resultclass=old.Result))
