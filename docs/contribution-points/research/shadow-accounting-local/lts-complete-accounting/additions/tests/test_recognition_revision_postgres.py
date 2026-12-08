"""Private PostgreSQL 16 rehearsal of optional 054 on exact frozen base.
These tests are intentionally NOT_RUN without the existing local runtime.
"""
from copy import deepcopy
from pathlib import Path
import json,subprocess,unittest
import test_recognition_unified_postgres as old
import test_recognition_overlap_postgres as overlap
import test_recognition_legacy_bridge_postgres as legacy
from test_recognition_overlap_reference import descriptor_rows,retained
import journal_reconcile as jr
import revision_reconcile as rr
W=old.WRITER;C=old.CUSTODIAN;S=old.SCORER

class RevisionPostgres(unittest.TestCase):
    setUpClass=classmethod(old.UnifiedPostgres.setUpClass.__func__)
    stage=old.UnifiedPostgres.stage;authorize=old.UnifiedPostgres.authorize;apply=old.UnifiedPostgres.apply
    register_open=overlap.OverlapPostgres.register_open;admit=overlap.OverlapPostgres.admit
    grant=overlap.OverlapPostgres.grant;post=overlap.OverlapPostgres.post;project=overlap.OverlapPostgres.project
    prior=overlap.OverlapPostgres.prior;successor_input=overlap.OverlapPostgres.successor_input;rotate=overlap.OverlapPostgres.rotate
    def fresh(self):
        root,db=legacy.CompatibilityPostgres.fresh(self)
        db.psql('-c',f"set {W}.mode='shadow'",'-f',old.MIG/'054_recognition_expansion_revisions_shadow.sql',timeout=90)
        return root,db
    def opening(self):
        root,db=self.fresh();f=old.cli(self.node,'tests/fixtures/recognition-revision-chain.mjs');b=f['bundle'];ds,pos,ver=descriptor_rows(b)
        empty=root/'empty-prior.json';empty.write_text('[]');b2=old.cli(self.node,'tests/fixtures/recognition-overlap-expansion.mjs','second',empty,45);ds2,_,_=descriptor_rows(b2)
        self.assertEqual((len(ds),len(ds2)),(1,1));config=root/'revision-priority.json';config.write_text(jr.canonical({'descriptors':ds+ds2,'expansionDigests':[b['digest'],b2['digest']],'options':{'clock':ver['policy']}}))
        sealed=old.cli(self.node,'tests/fixtures/recognition-overlap-priority-fixture.mjs',config);cuts,pins=sealed['cuts'],sealed['pins'];self.assertTrue(all(c['status']=='prepared-overlap-cut' for c in cuts))
        self.register_open(db,b);expected=retained(pos);entry=overlap.rows(cuts[0])[0];v=expected[entry['valuationDigest']];self.stage(db,v['payload'],entry['valuationDigest'],v['accountingDigest']);self.assertEqual(self.admit(db,cuts[0],pins[0]),'t')
        event=self.grant(db,entry);self.post(db,event);self.assertEqual(self.project(db),1);self.assertEqual(overlap.export(db)['movements'][0]['digest'],f['originalMovement']);rr.verify_revisions(b,f['revisions'],f['originalMovement'])
        return root,db,f,cuts,pins,expected
    def prepare_revision(self,db,r):
        self.assertEqual(old.call(db,C,'register_expansion_revision',(r['wire'],r['digest'])),'t')
        self.assertEqual(old.call(db,C,'register_expansion_revision',(r['wire'],r['digest'])),'f')
        a=(r['payload'],r['valuationDigest'],r['previous'])
        self.assertEqual(json.loads(old.call(db,S,'record_valuation',a))['status'],'valuation_recorded')
        self.assertEqual(json.loads(old.call(db,S,'record_valuation',a))['status'],'exact_replay')
        self.assertEqual(json.loads(db.call(old.ACCOUNTING,W,'authorize_shadow',(r['event'],r['valuationDigest'],r['accountingDigest'],'complete','clear',r['previous'],old.EXPIRY)))['status'],'authorization_recorded')
    def post_revision(self,db,r):
        self.post(db,r['event']);self.assertEqual(self.project(db),1);self.assertEqual(overlap.export(db)['movements'][-1]['digest'],r['movement'])
    def audit(self,db,f,rs,others=()):return rr.audit_movements(f['bundle'],rs,f['originalMovement'],overlap.export(db),others)
    def test_exact_revision_chain_with_overlapping_successor_and_terminal_zero(self):
        root,db,f,c,p,expected=self.opening();rs=f['revisions'];self.prepare_revision(db,rs[0])
        # Original correction remains authorized while the distinct successor is admitted.
        b,cov,n,more,_=self.successor_input(root,db,'second',45,c[1],expected)
        self.assertEqual(self.rotate(db,c[0],b,cov,n,p[1]),'t');self.post(db,self.grant(db,overlap.rows(n)[0]));self.assertEqual(self.project(db),1)
        self.post_revision(db,rs[0]);self.assertEqual(self.audit(db,f,rs[:1],(b,))['totalMinor'],600)
        for i,r in enumerate(rs[1:],2):
            self.prepare_revision(db,r);self.post_revision(db,r);a=self.audit(db,f,rs[:i],(b,));self.assertEqual(a['totalMinor'],[600,1300,300][i-2]);self.assertEqual(a['origins'],2)
        self.assertEqual(db.psql('-c',f'select count(*) from {W}.expansion_revisions'),'4')
        self.assertEqual(db.psql('-c',f'select count(*) from {W}.expansion_revision_authorizations'),'4')
        expected.update(more);expected.update({r['valuationDigest']:{'payload':r['payload'],'accountingDigest':r['accountingDigest']} for r in rs});prior,_=self.prior(db,expected)
        self.assertEqual(next(row for row in prior if row['workId']==f['original']['workId'])['newUnits'],f['original']['newUnits'])
        print('Actual overlapping correction chain: 10.00 -> 3.00 -> 3.00 -> 10.00 -> 0.00; unrelated 3.00 retained; original units reserved.',flush=True)
    def test_exact_roles_and_independent_recalculation(self):
        _,db,f,_,_,_=self.opening();r=f['revisions'][0];before=overlap.export(db)
        for role in (S,old.ACCOUNTING,old.RUNNER):
            with self.assertRaises(subprocess.CalledProcessError) as err:old.call(db,role,'register_expansion_revision',(r['wire'],r['digest']))
            self.assertIn('permission denied',err.exception.stderr)
        doc=jr.exact_json(r['wire']);doc['valuation']['amountMinor']+=1;tamper=old.repack(doc)
        with self.assertRaises(subprocess.CalledProcessError) as err:old.call(db,C,'register_expansion_revision',(tamper['wire'],tamper['digest']))
        self.assertIn('revision differs from independently recomputed valuation',err.exception.stderr)
        self.assertEqual(overlap.export(db),before);self.prepare_revision(db,r)
        with self.assertRaises(subprocess.CalledProcessError) as err:old.call(db,S,'record_valuation',(r['payload']+' ',r['valuationDigest'],r['previous']))
        self.assertIn('revision scorer bytes or predecessor changed',err.exception.stderr)
        self.post_revision(db,r);self.assertEqual(self.audit(db,f,[r])['totalMinor'],300)
    def test_rollback_exact_retry_and_stale_predecessor(self):
        _,db,f,_,_,_=self.opening();r=f['revisions'][0];self.prepare_revision(db,r);before=overlap.export(db)
        # Original apply_shadow executes the actual movement and trigger transaction, then rollback.
        result=db.psql('-c',f"begin; set local role {old.RUNNER}; set local {W}.mode='shadow'; select {W}.apply_shadow({old.quote(r['event'])}); rollback;")
        self.assertIn('hypothetical_recorded',result);self.assertEqual(overlap.export(db),before)
        self.post_revision(db,r);a=self.audit(db,f,[r]);self.assertEqual((a['movements'],a['totalMinor']),(2,300))
        doc=jr.exact_json(r['wire']);doc['decision']['body']['reasonDigest']='1'*64;tamper=old.repack(doc)
        with self.assertRaises(subprocess.CalledProcessError) as err:old.call(db,C,'register_expansion_revision',(tamper['wire'],tamper['digest']))
        self.assertIn('revision requires exact current movement head',err.exception.stderr)
        self.assertEqual(self.audit(db,f,[r]),a)
    def test_withdrawal_blocks_unposted_revision(self):
        _,db,f,c,_,_=self.opening();r=f['revisions'][0];self.prepare_revision(db,r)
        self.assertEqual(db.call(C,W,'withdraw_unified_cut',(c[0]['digest'],)),'t');before=overlap.export(db)
        try:res=self.apply(db,r['event']);self.assertNotEqual(res.get('status'),'hypothetical_recorded')
        except subprocess.CalledProcessError as err:self.assertIn('revision requires active overlapping custody',err.stderr)
        self.assertEqual(overlap.export(db),before);self.assertEqual(len(before['movements']),1)
    def test_revision_checkpoint_commits_exact_custody_and_auth(self):
        _,db,f,_,_,_=self.opening();r=f['revisions'][0];scope=jr.digest('revision checkpoint scope');authority=jr.digest('revision checkpoint authority');db.call('lts_recognition_snapshot_custodian','lts_recognition_delta','advance_epoch',(scope,1,authority));role='lts_recognition_snapshot_reconciler'
        checkpoint=lambda:json.loads(db.call(role,W,'strict_restore_checkpoint',()))['journalDigest']
        a=checkpoint();self.prepare_revision(db,r);b=checkpoint();self.post_revision(db,r);c=checkpoint();self.assertEqual(len({a,b,c}),3);self.assertEqual(self.audit(db,f,[r])['totalMinor'],300)
if __name__=='__main__':unittest.main(testRunner=unittest.TextTestRunner(verbosity=2,resultclass=old.Result))
