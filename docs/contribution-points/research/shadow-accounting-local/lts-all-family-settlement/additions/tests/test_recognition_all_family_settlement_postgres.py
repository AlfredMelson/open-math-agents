"""One actual PostgreSQL 16 rehearsal combining original obligations from all
four recognition families with protected 029 obligations, under 053 and 054.
No new family is admitted to a successor; the existing fence must still deny it.
"""
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from threading import Barrier
import json,subprocess,unittest
import test_recognition_unified_postgres as old
import test_recognition_overlap_postgres as overlap
import test_recognition_legacy_bridge_postgres as legacy
import test_recognition_revision_postgres as revision
from test_recognition_overlap_reference import descriptor_rows,retained
import journal_reconcile as jr
import overlap_reconcile as orc
import unified_reconcile as ur
import settlement_continuity as sc
from shadow_publication import ShadowPublication
W,C,S=old.WRITER,old.CUSTODIAN,old.SCORER


def stable(x):
    """Export arrays without explicit SQL ordering are compared as multisets."""
    return {k:sorted(v,key=jr.canonical) if isinstance(v,list) else v for k,v in x.items()}


class AllFamilySettlementPostgres(unittest.TestCase):
    setUpClass=classmethod(old.UnifiedPostgres.setUpClass.__func__)
    fresh=revision.RevisionPostgres.fresh
    stage=old.UnifiedPostgres.stage;authorize=old.UnifiedPostgres.authorize;apply=old.UnifiedPostgres.apply
    descriptor=old.UnifiedPostgres.descriptor;seal=old.UnifiedPostgres.seal
    admit=overlap.OverlapPostgres.admit;rotate=overlap.OverlapPostgres.rotate
    grant=overlap.OverlapPostgres.grant;post=overlap.OverlapPostgres.post;project=overlap.OverlapPostgres.project
    successor_input=overlap.OverlapPostgres.successor_input
    prepare_legacy=legacy.CompatibilityPostgres.prepare_legacy;register=legacy.CompatibilityPostgres.register
    owed=legacy.CompatibilityPostgres.owed

    def legacy_audit(self,db,projected=None):
        ex=overlap.export(db)
        return legacy.bridge.audit(self.plan,legacy.snapshot(db),legacy.outbox(db),[r['entry'] for r in ex['reserved_entries']],projected=projected)

    def prior(self,db,expected):
        # The qualified rotation helper assumes all incumbents are automated.
        # Independently validate the protected-legacy inventory as well, rather
        # than trusting a mixed SQL coverage census to identify its own inputs.
        ex=overlap.export(db);orig={r['movement_digest']:r for r in ex['origins']}
        units={}
        for u in ex['units']:units.setdefault(u['achievement_digest'],[]).append(u['unit_digest'])
        heads={r['work_id']:r for r in sorted(ex['movements'],key=lambda r:r['sequence'])}
        inc=json.loads(old.call(db,C,'rotation_incumbents',()))
        _,protected=legacy.bridge.prior_coverage(self.plan)
        self.assertEqual(sorted([i for i in inc if i['sourceKind']=='legacy029'],key=jr.canonical),sorted(protected,key=jr.canonical))
        for i in inc:
            if i['sourceKind']=='legacy029':continue
            self.assertEqual(i['sourceKind'],'automated');o=orig[i['sourceId']]
            self.assertEqual(i['prior'],{'workId':o['work_id'],'achievementDigest':o['achievement_digest'],'newUnits':sorted(units[o['achievement_digest']]),'basisDigest':jr.digest(['lts.unified.incumbent-basis.v1',o['valuation_digest']])})
        # Also prove there is no omitted booked incumbent, not only that each
        # supplied incumbent has a valid mapping.
        self.assertEqual({i['sourceId'] for i in inc if i['sourceKind']=='automated'},
                         {r['digest'] for r in ex['movements'] if r['purpose_id']!=sc.FAMILIES[0]})
        prior=[i['prior'] for i in inc]
        for work,r in heads.items():
            if r['purpose_id']!=sc.FAMILIES[0]:continue
            self.assertEqual(r['payload'],expected[r['valuation_digest']]['payload']);prior.append(jr.prior_for(jr.exact_json(r['payload'])))
        return sorted(prior,key=lambda r:r['workId']),inc

    def opening(self):
        root,db=self.fresh()
        opening,sources,maps=self.prepare_legacy(db);self.plan=self.register(db,opening,sources,maps)
        prior,inc=legacy.bridge.prior_coverage(self.plan)
        bench=old.cli(self.node,'scripts/recognition-integration/evidence.mjs',root/'e02.sqlite')
        math=old.cli(self.node,'tests/fixtures/recognition-mathematical-lifecycle.mjs',root/'math.sqlite','--native')
        handles=['github:18446744073709551614','github:18446744073709551615','github:101','github:202']
        pub=ShadowPublication(db,jr.digest('overlap all family settlement scratch'),sorted(handles),semantic_frontier_digest=bench['frontierDigest'],semantic_frontier_wire=bench['frontierWire'],mathematical_policies=math['policies'])
        pf=root/'prior.json';pf.write_text(jr.canonical(prior));b1=old.cli(self.node,'tests/fixtures/recognition-overlap-expansion.mjs','native-opening',pf,40);b2=old.cli(self.node,'tests/fixtures/recognition-overlap-expansion.mjs','native-successor',pf,45)
        ds,positive,firstv=descriptor_rows(b1);ds2,_,_=descriptor_rows(b2);self.assertEqual((len(ds),len(ds2)),(43,1))
        wire=jr.exact_json(b1['wire']);p=firstv['policy']
        self.assertEqual(old.call(db,C,'register_expansion_policy',(wire['policyWire'],wire['registryWire'],jr.canonical(wire['approval']),jr.fact(wire['approval'],'expansion-calibration'))),jr.digest(p))
        cov=jr.coverage_input(incumbents=inc)
        self.assertGreater(int(old.call(db,C,'activate_expansion_cut',(b1['wire'],b1['digest'],cov['wire'],cov['digest']))),0)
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
        other=overlap.rows(self.seal(root,db,incumbents,b1));self.assertEqual(len(other),6)
        m=old.cli(self.node,'tests/fixtures/recognition-marginal-journal-fixture.mjs','[800,900,800,600]',b1['digest']);marginal=m['marginal'];mv=ur.marginal(marginal)
        self.assertEqual(old.call(db,C,'activate_marginal_cut',(marginal['wire'],marginal['digest'])),'t')
        for d,r in mv.items():expected[d]=self.stage(db,jr.canonical(r['valuation']),d,r['accountingDigest'])
        other+=overlap.rows(m['unified']);f=root/'mixed-priority.json';f.write_text(jr.canonical({'firstDescriptors':ds,'secondDescriptor':ds2[0],'expansionDigests':[b1['digest'],b2['digest']], 'options':{'clock':firstv['policy'],'openingOtherEntries':other,'marginalCutDigest':marginal['digest']}}))
        sealed=old.cli(self.node,'tests/fixtures/recognition-overlap-priority-fixture.mjs',f);cuts,pins=sealed['cuts'],sealed['pins'];self.assertEqual(len(overlap.rows(cuts[0])),51);self.assertEqual(self.admit(db,cuts[0],pins[0]),'t')
        return root,db,cuts,pins,expected,marginal

    def audit(self,db,chain,pins,expected,marginal,posted,authorized,label):
        ex=overlap.export(db);independent=orc.verify_overlap(chain,pins,expected,ex,marginal)
        entries=[e for c in chain for e in overlap.rows(c)]
        a=sc.audit(entries,expected,ex,independent,posted,authorized)
        b=self.legacy_audit(db)
        print('ALL_FAMILY_STAGE '+jr.canonical({'stage':label,'recognition':a,'legacy':b}),flush=True)
        return a,b,ex

    def test_all_family_originals_and_protected_legacy_cross_successor(self):
        root,db,cuts,pins,expected,marginal=self.opening();chain=[cuts[0]];entries=overlap.rows(cuts[0]);by={e['valuationDigest']:e for e in entries}
        deferred=sc.choose_deferred(entries,expected);late=set(deferred.values());self.assertEqual(len(late),4)
        # Test both modes of preserving a right: already authorized, and
        # independently reserved but not yet authorized at the parent cut.
        pre={deferred[sc.FAMILIES[1]],deferred[sc.FAMILIES[3]]}
        posted=set(by)-late;authorized=posted|pre
        events={d:self.grant(db,by[d]) for d in sorted(authorized)}
        for d in sorted(posted):self.post(db,events[d])
        self.assertEqual(self.project(db),47)
        a,b,opening=self.audit(db,chain,pins[:1],expected,marginal,posted,authorized,'parent')
        self.assertEqual((a['movements'],a['pending'],a['authorized']),(47,4,49));self.assertTrue(all(v>0 for v in a['outstandingMinorByFamily'].values()))
        self.assertEqual(a['totalMinor']+sum(a['outstandingMinorByFamily'].values()),19830)
        self.assertEqual((b['releasedMinor'],b['outstandingMinor'],b['newReleases']),(50,400,0))
        bundle,cov,n,more,_=self.successor_input(root,db,'native-successor',45,cuts[1],expected)
        staged=overlap.export(db);before_checkpoint=legacy.owner_sql(db,f'select {W}.strict_journal_digest()')
        # Exercise the actual SQL fence, not a local imitation. These malformed
        # purpose substitutions are NOT genuine new family-specific candidates.
        for purpose in sc.FAMILIES[1:]:
            changed=deepcopy(jr.exact_json(n['wire']));changed['entries'][0]['purposeId']=purpose
            with self.assertRaises(subprocess.CalledProcessError) as err:self.rotate(db,chain[0],bundle,cov,old.repack(changed),pins[1])
            self.assertIn('overlap successor only admits original expansion candidates',err.exception.stderr)
            self.assertEqual(stable(overlap.export(db)),stable(staged))
            self.assertEqual(legacy.owner_sql(db,f'select {W}.strict_journal_digest()'),before_checkpoint)
        self.assertEqual(self.rotate(db,chain[0],bundle,cov,n,pins[1]),'t');self.assertEqual(self.rotate(db,chain[0],bundle,cov,n,pins[1]),'f')
        chain.append(n);expected.update(more);new=overlap.rows(n)[0];d=new['valuationDigest'];self.assertNotIn(d,by)
        sc.preserved(opening,overlap.export(db))
        events[d]=self.grant(db,new);authorized.add(d);self.post(db,events[d]);posted.add(d);self.assertEqual(self.project(db),1)
        a,b,successor=self.audit(db,chain,pins,expected,marginal,posted,authorized,'successor-before-old-settlement')
        self.assertEqual((a['movements'],a['pending'],a['authorized']),(48,4,50));self.assertEqual(a['totalMinor']+sum(a['outstandingMinorByFamily'].values()),20130)
        self.assertEqual((b['releasedMinor'],b['outstandingMinor']),(50,400))
        # Wrong accounting evidence remains invalid after successor activation.
        for old_d in sorted(late-pre):
            with self.assertRaises(subprocess.CalledProcessError):self.authorize(db,by[old_d],'fixture:wrong-after-'+old_d,account='0'*64)
            self.assertEqual(stable(overlap.export(db)),stable(successor))
            events[old_d]=self.grant(db,by[old_d]);authorized.add(old_d)
            successor=overlap.export(db)
        # Synchronized concurrent invocations, including a duplicate automated
        # authorization and duplicate protected release. No claim about the
        # number of simultaneously observed PostgreSQL lock waiters.
        duplicate=deferred[sc.FAMILIES[2]];release=self.owed(self.plan)
        jobs=[('automated',d) for d in sorted(late)]+[('automated',duplicate),('legacy',None),('legacy',None)]
        barrier=Barrier(len(jobs),timeout=30)
        def execute(job):
            kind,d=job;barrier.wait()
            return legacy.command_sql(db,release,legacy.LEGACY) if kind=='legacy' else self.apply(db,events[d])
        with ThreadPoolExecutor(max_workers=len(jobs)) as executor:results=list(executor.map(execute,jobs))
        for d in late:
            outcomes=[r for job,r in zip(jobs,results) if job==('automated',d)]
            self.assertEqual(sorted(r['status'] for r in outcomes),['exact_replay','hypothetical_recorded'] if d==duplicate else ['hypothetical_recorded'])
            for r in outcomes:
                if r['status']=='hypothetical_recorded':self.assertIs(r['earned'],False)
            self.assertEqual(self.apply(db,events[d])['status'],'exact_replay')
        self.assertEqual(results[-2],results[-1]);self.assertEqual(results[-1]['status'],'released_shadow');self.assertIs(results[-1]['earned'],False)
        posted|=late;self.assertEqual(self.project(db),4)
        a,b,closing=self.audit(db,chain,pins,expected,marginal,posted,authorized,'settled');sc.preserved(opening,closing)
        self.assertEqual((a['movements'],a['pending'],a['authorized'],a['totalMinor']),(52,0,52,20130))
        self.assertEqual((b['releasedMinor'],b['outstandingMinor'],b['newReleases']),(250,200,1))
        # Keep the protected legacy ledger and its projection separate.
        opening_outbox=sorted(legacy.outbox(db),key=lambda event:event['position']);self.assertEqual(len(opening_outbox),5)
        self.assertTrue(all(event['projected_at'] is None for event in opening_outbox))
        sql="select contribution_points_v1.project_shadow('fixture:all-family-legacy-project',64)"
        ack=json.loads(legacy.owner_sql(db,sql));self.assertEqual((ack['status'],ack['earned'],ack['processed'],ack['checkpoint_count']),('projected',False,5,'5'))
        self.assertEqual(ack['event_ids'],[e['id'] for e in opening_outbox]);self.assertEqual(json.loads(legacy.owner_sql(db,sql)),ack)
        self.assertEqual(db.psql('-c','select count(*) from contribution_points_v1.projection_receipts'),'5')
        self.assertEqual(db.psql('-c','select count(*) from contribution_points_v1.outbox where projected_at is null'),'0')
        projected=json.loads(db.psql('-c',"select coalesce(jsonb_object_agg(beneficiary,minor),'{}'::jsonb) from (select e.beneficiary,sum(e.amount) minor from contribution_points_v1.projected_entitlements e join contribution_points_v1.projected_pools p using(work_id,basis) where p.status='released_shadow' group by e.beneficiary) q"))
        audited=self.legacy_audit(db,projected);self.assertEqual(audited,b)
        # Withdrawal is a global enable switch. It may not allow a new award
        # authorization, erase the original rights, or alter either balance.
        self.assertEqual(db.call(C,W,'withdraw_unified_cut',(n['digest'],)),'t');withdrawn=overlap.export(db)
        self.assertIsNone(withdrawn['active_cut']);sc.preserved(closing,withdrawn)
        self.assertEqual(stable({k:v for k,v in withdrawn.items() if k!='active_cut'}),stable({k:v for k,v in closing.items() if k!='active_cut'}))
        for purpose,old_d in deferred.items():
            with self.assertRaises(subprocess.CalledProcessError):self.authorize(db,by[old_d],'fixture:withdrawn-'+old_d)
        self.assertEqual(stable(overlap.export(db)),stable(withdrawn));self.assertEqual(self.legacy_audit(db,projected),audited)
        print('ALL_FAMILY_SETTLEMENT_OK '+jr.canonical({'recognitionMovements':52,'recognitionMinor':20130,'protectedLegacyReleasedMinor':250,'protectedLegacyOutstandingMinor':200,'newNonExpansionSuccessorsAdmitted':0,'earned':False}),flush=True)

if __name__=='__main__':unittest.main(testRunner=unittest.TextTestRunner(verbosity=2,resultclass=old.Result))
