"""PostgreSQL 16 shadow-only integration with the original 029 writer.
This suite has no production adapters, permissions, or real Solution Points.
"""
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from pathlib import Path
import json,subprocess,unittest
import test_recognition_unified_postgres as old
import test_recognition_overlap_postgres as overlap
from test_recognition_legacy_bridge_reference import commands
from test_recognition_overlap_reference import descriptor_rows,retained
import journal_reconcile as jr
import overlap_reconcile as orc
import legacy_bridge as bridge
W=old.WRITER;C=old.CUSTODIAN;S=old.SCORER
LEGACY='lts_recognition_protected_legacy_runner'


def owner_sql(db,statement):return db.psql('-c',f"begin; set local {W}.mode='shadow'; set local contribution_points_v1.mode='shadow'; set local contribution_points_v1.intake='on'; set local contribution_points_v1.recognition='on'; set local contribution_points_v1.accounting='on'; set local contribution_points_v1.projection='on'; {statement}; commit;",timeout=90)


def command_sql(db,command,role=None,rollback=False):
    prefix=f'set local role {role}; ' if role else ''
    f=f'{W}.apply_protected_legacy_release' if role else 'contribution_points_v1.apply_shadow'
    q=f"{prefix}select {f}({old.quote(jr.canonical(command))}::jsonb)"
    if rollback:return db.psql('-c',f"begin; set local role {role}; set local {W}.mode='shadow'; set local contribution_points_v1.mode='shadow'; set local contribution_points_v1.accounting='on'; select {f}({old.quote(jr.canonical(command))}::jsonb); rollback;",timeout=90)
    return json.loads(owner_sql(db,q))


def snapshot(db):return json.loads(owner_sql(db,f'select {W}.legacy_bridge_snapshot()'))
def outbox(db):return json.loads(db.psql('-c',"select coalesce(jsonb_agg(to_jsonb(o)),'[]'::jsonb) from contribution_points_v1.outbox o"))

class CompatibilityPostgres(unittest.TestCase):
    setUpClass=classmethod(old.UnifiedPostgres.setUpClass.__func__)
    descriptor=old.UnifiedPostgres.descriptor;stage=old.UnifiedPostgres.stage;authorize=old.UnifiedPostgres.authorize;apply=old.UnifiedPostgres.apply
    admit=overlap.OverlapPostgres.admit;rotate=overlap.OverlapPostgres.rotate;grant=overlap.OverlapPostgres.grant;post=overlap.OverlapPostgres.post;project=overlap.OverlapPostgres.project
    seal=old.UnifiedPostgres.seal;register_open=overlap.OverlapPostgres.register_open
    prior=overlap.OverlapPostgres.prior;successor_input=overlap.OverlapPostgres.successor_input
    def fresh(self):
        root,db=overlap.OverlapPostgres.fresh(self)
        db.psql('-c',f"set {W}.mode='shadow'",'-f',old.MIG/'053_recognition_protected_legacy_shadow.sql',timeout=90)
        return root,db
    def prepare_legacy(self,db):
        mappings=[]
        for label,amount,released,authorized in [('already',50,True,True),('owed',200,False,True),('unresolved',200,False,False)]:
            cs,release=commands(label,amount)
            for command,status in zip(cs,('captured','decision_recorded','clearance_recorded','authorization_recorded','prepared_shadow')):
                result=command_sql(db,command);self.assertEqual(result['status'],status);self.assertFalse(result['earned'])
            if released:self.assertEqual(command_sql(db,release)['status'],'released_shadow')
            mappings.append({'poolId':cs[-1]['id'],'workId':'legacy:'+jr.digest(['protected work',label]),'achievementDigest':jr.digest(['protected effect',label]),'newUnits':[jr.digest(['protected unit',label])],'admissionOrdinal':10,'release':release if authorized and not released else None})
        opening=snapshot(db);sources=json.loads(old.call(db,C,'expansion_incumbents',()))
        return opening,sources,mappings
    def register(self,db,opening,sources,mappings):
        plan=bridge.seal(opening,sources,mappings,20,jr.digest('independent synthetic prepared obligation census'))
        self.assertEqual(old.call(db,C,'register_legacy_bridge',(plan['wire'],plan['digest'])),'t')
        self.assertEqual(old.call(db,C,'register_legacy_bridge',(plan['wire'],plan['digest'])),'f')
        return plan
    def bundles(self,root,plan):
        prior,inc=bridge.prior_coverage(plan);p=root/'legacy-prior.json';p.write_text(jr.canonical(prior));bundles=[];descriptors=[];expected={}
        for mode,ordinal in [('first',40),('second',45)]:
            b=old.cli(self.node,'tests/fixtures/recognition-overlap-expansion.mjs',mode,p,ordinal);ds,positive,verified=descriptor_rows(b);self.assertEqual(len(ds),1);descriptors+=ds;expected.update(retained(positive));bundles.append(b)
        f=root/'bridge-fixture.json';f.write_text(jr.canonical({'descriptors':descriptors,'expansionDigests':[b['digest'] for b in bundles],'options':{'clock':jr.verify_bundle(bundles[0])['policy']}}))
        sealed=old.cli(self.node,'tests/fixtures/recognition-overlap-priority-fixture.mjs',f)
        self.assertTrue(all(c['status']=='prepared-overlap-cut' for c in sealed['cuts']))
        return bundles,sealed['cuts'],sealed['pins'],expected,jr.coverage_input(incumbents=inc)
    def open(self,root,db,plan):
        bs,cuts,pins,expected,cov=self.bundles(root,plan);wire=jr.exact_json(bs[0]['wire']);p=jr.verify_bundle(bs[0])['policy']
        self.assertEqual(old.call(db,C,'register_expansion_policy',(wire['policyWire'],wire['registryWire'],jr.canonical(wire['approval']),jr.fact(wire['approval'],'expansion-calibration'))),jr.digest(p))
        self.assertGreater(int(old.call(db,C,'activate_expansion_cut',(bs[0]['wire'],bs[0]['digest'],cov['wire'],cov['digest']))),0)
        row=overlap.rows(cuts[0])[0];r=expected[row['valuationDigest']];self.stage(db,r['payload'],row['valuationDigest'],r['accountingDigest']);self.assertEqual(self.admit(db,cuts[0],pins[0]),'t')
        return bs,cuts,pins,expected,cov
    def ready(self):
        root,db=self.fresh();opening,sources,maps=self.prepare_legacy(db);plan=self.register(db,opening,sources,maps);return root,db,plan,self.open(root,db,plan)
    def audit(self,db,plan):
        ex=overlap.export(db);return bridge.audit(plan,snapshot(db),outbox(db),[r['entry'] for r in ex['reserved_entries']])
    def owed(self,plan):return next(r['release'] for r in bridge.read_plan(plan)['entries'] if r['release'] is not None)
    def test_actual_protected_release_concurrent_with_successor_and_old_award(self):
        root,db,plan,(bs,cuts,pins,expected,cov)=self.ready();release=self.owed(plan)
        initial=self.audit(db,plan);self.assertEqual((initial['releasedMinor'],initial['outstandingMinor']),(50,400))
        old_event=self.grant(db,overlap.rows(cuts[0])[0]);row=overlap.rows(cuts[1])[0];r=expected[row['valuationDigest']]
        # Neither the old recognition authorization nor protected legacy release
        # has settled when the new expansion cut becomes active.
        self.assertEqual(old.call(db,S,'stage_overlap_valuation',(bs[1]['digest'],r['payload'],row['valuationDigest'])),'t')
        self.assertEqual(self.rotate(db,cuts[0],bs[1],cov,cuts[1],pins[1]),'t')
        self.assertEqual(self.rotate(db,cuts[0],bs[1],cov,cuts[1],pins[1]),'f')
        newer=self.grant(db,row);self.post(db,newer)
        with ThreadPoolExecutor(max_workers=3) as executor:
            fs=[executor.submit(command_sql,db,release,LEGACY),executor.submit(self.post,db,old_event),executor.submit(command_sql,db,release,LEGACY)]
            results=[f.result() for f in fs];self.assertEqual(results[0],results[2]);self.assertEqual(results[0]['status'],'released_shadow')
        self.assertEqual(self.project(db),2)
        ex=overlap.export(db);result=orc.verify_overlap(cuts,pins,expected,ex)
        self.assertEqual((result['movements'],result['totalMinor'],result['pending']),(2,600,0))
        # The old 029 projection stays in its own namespace. Do not mix it
        # into the new recognition leaderboard or call either balance earned.
        # Unlike the automated projection's 500-row limit, frozen migration
        # 029 requires a legacy projector batch size between 1 and 64.
        opening_outbox=sorted(outbox(db),key=lambda event:event['position'])
        self.assertEqual(len(opening_outbox),5)
        self.assertTrue(all(event['projected_at'] is None for event in opening_outbox))
        with self.assertRaises(subprocess.CalledProcessError) as oversized:
            owner_sql(db,"select contribution_points_v1.project_shadow('fixture:legacy-project-oversized',500)")
        self.assertIn('invalid projector batch or limit',oversized.exception.stderr)
        self.assertEqual(sorted(outbox(db),key=lambda event:event['position']),opening_outbox)
        project_sql="select contribution_points_v1.project_shadow('fixture:legacy-project',64)"
        ack=json.loads(owner_sql(db,project_sql))
        self.assertEqual((ack['status'],ack['earned'],ack['processed'],ack['checkpoint_count']),('projected',False,5,'5'))
        self.assertEqual(ack['event_ids'],[event['id'] for event in opening_outbox])
        self.assertEqual(ack['last_position'],str(opening_outbox[-1]['position']))
        self.assertEqual(json.loads(owner_sql(db,project_sql)),ack)
        self.assertEqual(db.psql('-c','select count(*) from contribution_points_v1.projection_receipts'),'5')
        self.assertEqual(db.psql('-c','select count(*) from contribution_points_v1.outbox where projected_at is null'),'0')
        projected=json.loads(db.psql('-c',"select coalesce(jsonb_object_agg(beneficiary,minor),'{}'::jsonb) from (select e.beneficiary,sum(e.amount) minor from contribution_points_v1.projected_entitlements e join contribution_points_v1.projected_pools p using(work_id,basis) where p.status='released_shadow' group by e.beneficiary) q"))
        audit=bridge.audit(plan,snapshot(db),outbox(db),[r['entry'] for r in ex['reserved_entries']],projected=projected)
        self.assertEqual((audit['releasedMinor'],audit['outstandingMinor'],audit['newReleases'],audit['earned']),(250,200,1,False));print('Legacy separate reconciliation:',json.dumps(audit,sort_keys=True),flush=True)
    def test_omitted_legacy_inventory_and_pre_cut_clock_rejected(self):
        root,db=self.fresh();opening,sources,maps=self.prepare_legacy(db);plan=bridge.seal(opening,sources,maps,20,jr.digest('fixture exact census'));doc=jr.exact_json(plan['wire'])
        for mode in ('omitted','late'):
            x=deepcopy(doc)
            if mode=='omitted':x['entries'].pop();reason='legacy bridge incomplete pool inventory'
            else:x['entries'][0]['admissionOrdinal']=20;reason='legacy bridge opening or normalized basis differs'
            b=old.repack(x)
            with self.assertRaises(subprocess.CalledProcessError) as err:old.call(db,C,'register_legacy_bridge',(b['wire'],b['digest']))
            self.assertIn(reason,err.exception.stderr);self.assertEqual(db.psql('-c',f'select count(*) from {W}.legacy_bridge_cut'),'0')
        self.assertEqual(old.call(db,C,'register_legacy_bridge',(plan['wire'],plan['digest'])),'t')
        with self.assertRaises(subprocess.CalledProcessError) as denied:command_sql(db,self.owed(plan),LEGACY)
        self.assertIn('protected legacy exact release unavailable',denied.exception.stderr)
    def test_wrong_role_unmapped_new_award_and_rollback(self):
        root,db,plan,(bs,cuts,pins,expected,cov)=self.ready();release=self.owed(plan);before=snapshot(db);before_outbox=outbox(db)
        for role in (S,old.ACCOUNTING,old.RUNNER):
            self.assertEqual(db.psql('-c',f"select has_function_privilege('{role}','{W}.apply_protected_legacy_release(jsonb)','EXECUTE')"),'f')
        self.assertEqual(db.psql('-c',f"select has_function_privilege('{LEGACY}','contribution_points_v1.apply_shadow(jsonb)','EXECUTE')"),'f')
        changed={**release,'id':'fixture:modified'}
        with self.assertRaises(subprocess.CalledProcessError) as denied:command_sql(db,changed,LEGACY)
        self.assertIn('protected legacy command not sealed',denied.exception.stderr)
        with self.assertRaises(subprocess.CalledProcessError) as denied:command_sql(db,commands('new-postcut')[0][0])
        self.assertIn('protected legacy exact release unavailable',denied.exception.stderr)
        command_sql(db,release,LEGACY,rollback=True);self.assertEqual(snapshot(db),before);self.assertEqual(sorted(outbox(db),key=lambda o:o['id']),sorted(before_outbox,key=lambda o:o['id']))
        self.assertEqual(command_sql(db,release,LEGACY)['status'],'released_shadow');self.assertEqual(self.audit(db,plan)['newReleases'],1)
    def test_withdrawal_and_checkpoint_preserve_outstanding(self):
        root,db,plan,(bs,cuts,pins,expected,cov)=self.ready();release=self.owed(plan)
        initial=owner_sql(db,f'select {W}.strict_journal_digest()');self.assertEqual(db.call(C,W,'withdraw_unified_cut',(cuts[0]['digest'],)),'t')
        with self.assertRaises(subprocess.CalledProcessError) as denied:command_sql(db,release,LEGACY)
        self.assertIn('protected legacy exact release unavailable',denied.exception.stderr)
        self.assertEqual(self.audit(db,plan)['outstandingMinor'],400)
        changed=owner_sql(db,f'select {W}.strict_journal_digest()');self.assertNotEqual(json.loads(initial)['journalDigest'],json.loads(changed)['journalDigest'])
    def test_overlap_with_protected_legacy_is_not_a_new_expansion_award(self):
        root,db=self.fresh();opening,sources,maps=self.prepare_legacy(db);p=root/'prior.json';p.write_text('[]')
        original=old.cli(self.node,'tests/fixtures/recognition-overlap-expansion.mjs','first',p,40);ds,_,_=descriptor_rows(original)
        maps[1].update(workId=ds[0]['workId'],achievementDigest=ds[0]['effectDigest'],newUnits=ds[0]['units']);plan=self.register(db,opening,sources,maps);prior,inc=bridge.prior_coverage(plan)
        wire=jr.exact_json(original['wire']);policy=jr.verify_bundle(original)['policy'];self.assertEqual(old.call(db,C,'register_expansion_policy',(wire['policyWire'],wire['registryWire'],jr.canonical(wire['approval']),jr.fact(wire['approval'],'expansion-calibration'))),jr.digest(policy))
        badcov=jr.coverage_input()
        with self.assertRaises(subprocess.CalledProcessError) as denied:old.call(db,C,'activate_expansion_cut',(original['wire'],original['digest'],badcov['wire'],badcov['digest']))
        self.assertIn('incomplete expansion incumbent census',denied.exception.stderr)
        p.write_text(jr.canonical(prior));b=old.cli(self.node,'tests/fixtures/recognition-overlap-expansion.mjs','first',p,40);self.assertEqual(len(jr.verify_bundle(b)['entries']),0)
        good=jr.coverage_input(incumbents=inc);self.assertGreater(int(old.call(db,C,'activate_expansion_cut',(b['wire'],b['digest'],good['wire'],good['digest']))),0)
        self.assertEqual(db.psql('-c',f'select count(*) from {W}.movements'),'0');self.assertEqual(self.audit(db,plan)['outstandingMinor'],400)

    def test_existing_mixed_native_journal_after_bridge_migration(self):
        # Execute the entire previously qualified 52-movement mixed reader
        # scenario with 053 installed, but with no protected legacy inventory.
        overlap.OverlapPostgres.test_full_mixed_native_read_across_unsettled_originals(self)

if __name__=='__main__':unittest.main(testRunner=unittest.TextTestRunner(verbosity=2,resultclass=old.Result))
