"""Actual shadow PostgreSQL native reader qualification, with exact revision history.
The inherited browser scenario remains separate; no production DB or earned points.
"""
from copy import deepcopy
import hashlib, json, subprocess, unittest
import test_recognition_unified_postgres as old
import test_recognition_overlap_postgres as overlap
import test_recognition_revision_postgres as revision
from revision_publication import RevisionPublication
import journal_reconcile as jr
from shadow_publication import ShadowPublication, reconciler, READER
from records import RecordReader, encode
W=old.WRITER; C=old.CUSTODIAN

class RevisionPublicationPostgres(unittest.TestCase):
    setUpClass=classmethod(old.UnifiedPostgres.setUpClass.__func__)
    fresh=revision.RevisionPostgres.fresh;opening=revision.RevisionPostgres.opening
    stage=revision.RevisionPostgres.stage;authorize=revision.RevisionPostgres.authorize;apply=revision.RevisionPostgres.apply
    register_open=revision.RevisionPostgres.register_open;admit=revision.RevisionPostgres.admit
    grant=revision.RevisionPostgres.grant;post=revision.RevisionPostgres.post;project=revision.RevisionPostgres.project
    prior=revision.RevisionPostgres.prior;successor_input=revision.RevisionPostgres.successor_input;rotate=revision.RevisionPostgres.rotate
    prepare_revision=revision.RevisionPostgres.prepare_revision;post_revision=revision.RevisionPostgres.post_revision

    def scenario(self):
        root,db,f,c,p,expected=self.opening()
        handles={'github:101':'fixture-prover','github:202':'fixture-verifier'}
        # The existing v3 reader requires a nonempty mathematical policy list.
        # Register actual sealed synthetic math policies, but do not book their
        # awards in this deliberately expansion-only revision experiment.
        math=old.cli(self.node,'tests/fixtures/recognition-mathematical-lifecycle.mjs',root/'revision-public-math.sqlite','--native')
        pub=ShadowPublication(db,jr.digest('revision publication scratch'),sorted(handles),mathematical_policies=math['policies'])
        for prefix in ('047','036','044','048','052','055'):
            paths=list(old.MIG.glob(prefix+'_*.sql'));self.assertEqual(len(paths),1,prefix)
            db.psql('-c',f"set {W}.mode='shadow'",'-f',paths[0],timeout=90)
        verified=jr.verify_bundle(f['bundle']);policy=verified['policy'];pd=jr.digest(policy)
        self.assertEqual(db.call(C,W,'register_expansion_publication_rates',(pd,)),pd)
        for cat in jr.CATEGORIES:pub.policies[('lts-expansion-shadow',policy['revision'],pd,'expansion-'+cat.lower()+'-v1')]=jr.BANDS
        pub.policy_digests.add(pd);pub.overlap_native=True
        names=json.loads((old.ROOT/'lib/recognition/expansion/public-category-names.json').read_text())
        model=RevisionPublication(f,[],lambda:overlap.export(db),handles,names)
        pub.expansion_reconciler=model
        return root,db,f,c,p,expected,pub,model

    def publish(self,pub,model,want_minor,want_count):
        records,audit=model.snapshot()
        self.assertEqual((audit['totalMinor'],len(records)),(want_minor,want_count))
        pub.manifest=hashlib.sha256(encode(records).encode()).hexdigest()
        members=json.dumps(sorted(pub.actors),separators=(',',':'))
        pub.scope=jr.hash_text(f'local-shadow-publication:{pub.manifest}:{pub.policy_digest}:{members}')
        pub.authority=jr.hash_text(f'disposable-local-custody:{pub.scope}')
        pub.epoch=int(pub.control('advance_epoch',(pub.scope,pub.epoch+1,pub.authority)))
        pub.save_floor(pub.epoch);pub.previous=None
        self.assertEqual(pub.control('pin_publication_policies',(pub.epoch,pub.scope,pub.policy_digest,json.dumps(sorted(pub.policy_digests)),pub.authority)),reconciler.policy_set_digest(pub.policy_digest,pub.policy_digests))
        self.assertTrue(pub.renew())
        reader=RecordReader(pub,records,READER,'a'*64,comparison_witnesses={},already_installed=True)
        result=pub.read('leaderboard',(None,None,None,None,100))
        self.assertEqual(result['status'],'available');self.assertEqual({r['beneficiary_id']:r['amount_minor'] for r in result['items'] if r['amount_minor']},audit['balances'])
        for record in records:
            status,payload=reader.read('/recognition/v1/records?view=work&id='+record['id']+'&limit=1')
            self.assertEqual(status,200);self.assertEqual(payload['schema'],'lts.recognition.public.v3');self.assertEqual(payload['records'],[record]);self.assertFalse(payload['records'][0]['earned'])
        return reader,records

    def assert_record(self,db,pub,record,accepted):
        # Exact journal head validator, using the active certified cut. Owner
        # access is only for the local assertion; reader cannot invoke it.
        result=db.psql('-c',f"set {W}.mode='shadow'; select lts_recognition_records.expansion_record_in_cut({old.quote(encode(record))}::jsonb,c) from lts_recognition_delta.cuts c join lts_recognition_delta.pointer p on p.generation=c.generation where p.singleton and c.scope_digest={old.quote(pub.scope)}")
        self.assertEqual(result,'t' if accepted else 'f')

    def test_native_head_revisions_across_successor_and_reversal(self):
        root,db,f,c,p,expected,pub,model=self.scenario();work=f['original']['workId'];rs=f['revisions']
        _,opening=self.publish(pub,model,1000,1);self.assertEqual(opening[0]['valuation']['amountMinor'],1000)
        self.prepare_revision(db,rs[0]);b,cov,n,more,_=self.successor_input(root,db,'second',45,c[1],expected)
        self.assertEqual(self.rotate(db,c[0],b,cov,n,p[1]),'t');self.post(db,self.grant(db,overlap.rows(n)[0]));self.assertEqual(self.project(db),1)
        # Before the old correction settles, publish the independently retained
        # unrelated original while the first award still has its original value.
        model=RevisionPublication(f,[b],model.exporter,model.actors,model.names);pub.expansion_reconciler=model
        self.publish(pub,model,1300,2)
        for i,r in enumerate(rs):
            if i:self.prepare_revision(db,r)
            self.post_revision(db,r);model.committed.append(r)
            reader,records=self.publish(pub,model,(600,600,1300,300)[i],2)
            head=next(q for q in records if q['id']==work);self.assertEqual(head['valuation']['amountMinor'],(300,300,1000,0)[i]);self.assertEqual(len(head['evidence']),i+2)
            self.assertEqual(head['valuation']['resultDigest'],r['valuationDigest']);self.assert_record(db,pub,head,True);self.assert_record(db,pub,opening[0],False)
            if i==1:self.assertEqual(head['valuation']['allocations'],[{'contributorId':'github:101','amountMinor':300}])
        self.assertEqual(head['valuation']['band'],'reversed');self.assertEqual(head['valuation']['allocations'],[]);self.assertEqual(len(head['contributors']),2)
        self.assertEqual(db.call(C,W,'withdraw_unified_cut',(n['digest'],)),'t');self.assertEqual(reader.read('/recognition/v1/records?view=work&id='+work+'&limit=1')[0],503)
        print('Actual native revision reader: 10 -> 3 -> 3 -> 10 -> 0; history intact, unrelated 3.00 retained, no earned points.',flush=True)

    def test_forged_and_stale_history_cannot_enter_reader(self):
        _,db,f,_,_,_,pub,model=self.scenario();r=f['revisions'][0]
        _,opening=self.publish(pub,model,1000,1)
        self.prepare_revision(db,r);self.post_revision(db,r);model.committed.append(r)
        _,records=self.publish(pub,model,300,1);correct=records[0]
        self.assert_record(db,pub,correct,True);self.assert_record(db,pub,opening[0],False)
        for field in ('amount','history','reference','shares','reversal','attribution'):
            bad=deepcopy(correct)
            if field=='amount':bad['valuation']['amountMinor']=1000
            elif field=='history':bad['valuation']['explanation'][0]['detail']='0.00 hypothetical points; allocations: none.'
            elif field=='reference':bad['evidence'][0]['summary']='Forged history'
            elif field=='shares':bad['valuation']['allocations'][0]['amountMinor']+=1
            elif field=='reversal':bad['valuation'].update(amountMinor=0,band='reversed',allocations=[])
            else:bad['contributors'].pop()
            self.assert_record(db,pub,bad,False)
        with self.assertRaises(subprocess.CalledProcessError) as err:
            db.call('lts_recognition_snapshot_reader','lts_recognition_records','revision_history_in_cut',(correct['id'],1000000))
        self.assertIn('permission denied',err.exception.stderr)

if __name__=='__main__':unittest.main(testRunner=unittest.TextTestRunner(verbosity=2,resultclass=old.Result))
