"""Synthetic, fenced mixed-journal review using the actual frozen publisher.

This never un-fences incumbent writers. It maps the known *fictional* opening
fixtures before expansion custody activates. No universal cross-family semantic
mapping, live authority, or independent capacity is inferred.
"""
from collections import Counter
from datetime import datetime, timedelta, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

import journal_reconcile as jr
WRITER="lts_automated_points"

ROOT=Path(__file__).resolve().parents[2]
CUSTODIAN='lts_recognition_shadow_custodian'
RECONCILER='lts_recognition_snapshot_reconciler'
MIGRATIONS=ROOT/'supabase/pending-review'
ACTORS={'github:18446744073709551614':'fixture-verifier','github:18446744073709551615':'fixture-prover'}


def call_large(db,role,function,args):
    # The exact signed plan may exceed OS argv limits. Use a private file.
    if role!=CUSTODIAN or function not in {'register_expansion_policy','activate_expansion_cut'}:
        raise ValueError('Unexpected expansion custody call')
    from shadow_publication import quote
    statement=f"begin; set local role {role}; set local {WRITER}.mode='shadow';\nselect {WRITER}.{function}({','.join(quote(a) for a in args)});\ncommit;\n"
    with tempfile.NamedTemporaryFile(mode='w',suffix='.sql',dir=db.path,delete=False) as f:
        f.write(statement);file=Path(f.name)
    try:return db.psql('-f',file,timeout=90)
    finally:file.unlink(missing_ok=True)


def normalized_opening(census, committed, benchmark, mathematics):
    """Explicit synthetic fixture mapping, not a general equivalence adapter.

    Compare exact immutable payloads to the opening journal and use the
    benchmark pair / mathematical comparison units for the known controls.
    """
    expected={}
    for write in benchmark['writes']:
        b=write.get('semanticBinding')
        if b is None:continue
        source=b['sourceBody'];value=json.loads(write['payload'])
        achievement=jr.digest(['fixture-e02-transition',source['baselineArtifactSha256'],source['candidateArtifactSha256']])
        expected[write['digest']]=(value,write['payload'],achievement,[jr.digest(['fixture-e02-capability',achievement])])
    for write in mathematics['writes']:
        value=json.loads(write['payload']);comparison=json.loads(write['comparisonWire'])
        jr.need(comparison[0]=='lts.mathematical-normalized-comparison.v1' and len(comparison) in (6,7), 'unexpected frozen mathematical comparison')
        units=sorted(set(comparison[5])-set(comparison[4]))
        achievement=write['binding'].get('achievementDigest')
        if not achievement and len(comparison)==7:achievement=comparison[6]
        if not achievement:achievement=jr.digest(['fixture-mathematical-achievement',value['workId']])
        jr.need(jr.is_digest(achievement) and units and all(jr.is_digest(u) for u in units),'unbound opening mathematical effect')
        expected[write['digest']]=(value,write['payload'],achievement,units)
    jr.need(len(expected)==len(census)==len(committed),'incomplete frozen opening census')
    by_id={m['digest']:m for m in committed}
    jr.need(len(by_id)==len(committed),'duplicate frozen movement')
    bindings=[];seen=set();achievements=set();units_seen=set()
    for item in census:
        jr.need(item['sourceKind']=='automated' and item['sourceId'] in by_id,'unexpected opening writer')
        m=by_id[item['sourceId']];d=m['valuationDigest'];v,payload,achievement,units=expected[d]
        jr.need(d not in seen and m['payload']==payload and jr.hash_text(payload)==d
                and m['workId']==v['workId'] and m['purposeId']==v['purposeId']
                and achievement not in achievements and not units_seen.intersection(units),'opening value or semantic fixture mismatch')
        prior={'workId':v['workId'],'achievementDigest':achievement,'newUnits':units,
               'basisDigest':jr.digest(['synthetic-opening-custody-v1',item['sourceDigest'],d,achievement,units])}
        bindings.append({**item,'prior':prior});seen.add(d);achievements.add(achievement);units_seen.update(units)
    jr.need(seen==set(expected),'missing frozen fixture movement')
    return bindings


def verify_native_admission_audit(bundle, verified, audit):
    """Cross-check the synthetic, already signature-verified JS admission fixture.
    Recompute E01 with the frozen metric. This is not a production source adapter.
    """
    import runpy
    jr.need(audit.get('schema') == 'lts.native.synthetic-admission-audit.v1' and
            audit.get('earned') is False and audit.get('postingAuthorized') is False and
            audit.get('bundleDigest') == bundle['digest'] and jr.is_digest(audit.get('priorityCutDigest')),
            'unbound native admission audit')
    wire = jr.exact_json(bundle['wire'])
    packets = {row['packet']['comparison']['body']['achievementDigest']: row['packet'] for row in wire['packets']}
    by_category = {row['category']: row for row in audit['rows']}
    jr.need(len(audit['rows']) == len(by_category) == len(packets) == 45 and set(by_category) == jr.CATEGORIES,
            'native admission coverage differs')
    registry = jr.exact_json(wire['registryWire'])
    domains = {jr.digest(['lts.expansion.domain.v1', d]): d for d in registry['domains']}
    for category, row in by_category.items():
        packet = packets.get(row['achievementDigest'])
        jr.need(packet is not None, 'missing verified native submission')
        outcome = packet['outcome']['body']; selection = row['selection']
        domain = domains[packet['frontier']['body']['domainDigest']]
        jr.need(domain['category'] == category and selection['targetId'] == domain['targetId'] and
                selection['artifactDigest'] == outcome['candidateArtifactDigest'] and
                selection['claimDigest'] == outcome['claimDigest'] and selection['actorId'] in outcome['observedActors'] and
                selection['admittedFrom'] == selection['admittedThrough'] == outcome['eventOrdinal'] == packet['clock']['body']['eventOrdinal'] and
                selection['policyDigest'] == jr.digest(verified['policy']) and
                selection['verificationDigests'] == [outcome['verificationDigest']] and
                selection['verificationTimes'] and all(type(t) is int and t >= selection['admittedThrough'] for t in selection['verificationTimes']),
                'native scoring packet is not the selected exact admission')
    short = audit['shortening']; packet = packets[by_category['E01']['achievementDigest']]
    domain = domains[packet['frontier']['body']['domainDigest']]
    metric = ROOT / 'tools/prooflen.py'; raw = metric.read_bytes()
    jr.need(hashlib.sha1(f'blob {len(raw)}\0'.encode() + raw).hexdigest() == '989a33b2cd9cbda33b76a0ce6d33d7b39129a264' and
            hashlib.sha256(raw).hexdigest() == short['metricDigest'], 'frozen length metric changed')
    strip = runpy.run_path(str(metric))['strip']
    baseline, candidate = short['baselineText'], short['candidateText']
    b, c = len(strip(baseline)), len(strip(candidate))
    jr.need(jr.hash_text(baseline) == short['baselineDigest'] == domain['baselineArtifactDigest'] and
            jr.hash_text(candidate) == short['candidateDigest'] == packet['outcome']['body']['candidateArtifactDigest'] and
            b == short['baselineChars'] and c == short['candidateChars'] and b-c >= 20 and c*100 <= b*95 and
            all(pair['baseline'] == b and pair['candidate'] == c for pair in packet['comparison']['body']['measurements']['pairs']) and
            short['earliestAdmittedOrdinal'] == by_category['E01']['selection']['admittedFrom'] < short['laterAliasAdmittedOrdinal'] and
            short['firstCheckedOrdinal'] == by_category['E01']['selection']['verificationTimes'][0] > short['laterAliasCheckedOrdinal'],
            'shortening source length or reverse-check priority changed')
    # Independently reproduce the ordinary illustrative cumulative curve for
    # this single original, not the general marginal writer (still unimplemented).
    value = max([0] + [n for bp,n in [(500,50),(1500,300),(3500,1000),(6000,2000)] if (b-c)*10000 >= b*bp])
    jr.need(value == short['marginalMinor'] == next(e['valuation']['amountMinor'] for e in verified['entries'].values() if e['category']=='E01'),
            'shortening amount differs from compatible ordinary fixture')
    return by_category, {'baselineChars':b, 'candidateChars':c, 'savedChars':b-c}


def make_records(verified, captured_at, names, admission=None):
    records=[]
    for e in sorted(verified['entries'].values(),key=lambda e:e['category']):
        v=e['valuation'];category=e['category'];name=names[category]
        contributors=[{'id':a['beneficiaryId'],'handle':ACTORS[a['beneficiaryId']], 'role':'Synthetic fixture beneficiary'} for a in v['allocations']]
        records.append({'id':v['workId'],'targetId':e['targetId'],'title':name,'summary':'Synthetic expansion outcome. The signed comparison and exact reconciled shadow award are for engineering review only.',
          'category':{'id':category,'title':name},'capturedAt':captured_at,'status':'recognized','provenance':'synthetic',
          'contributors':contributors,'evidence':[{'id':'synthetic-comparison','label':'Independently compared fixture outcome',
          'summary':'Only the synthetic comparison, receipt and custody bindings are represented. Restricted source content is never included.','url':None}],
          'valuation':{'amountMinor':v['amountMinor'],'band':v['band'],'policyRevision':v['policyRevision'],'policyDigest':v['policyDigest'],
              'evidenceDigest':v['evidenceDigest'],'resultDigest':e['valuationDigest'],'ruleId':v['ruleId'],
              'allocations':[{'contributorId':a['beneficiaryId'],'amountMinor':a['minor']} for a in v['allocations']],
              'explanation':[{'label':'New verified comparison units','detail':f"{len(v['newUnits'])} canonical units in the synthetic approved scope."},
               {'label':'Valuation','detail':f"The synthetic policy maps the verified increment to the {v['band']} band. This is not a real calibration."},
               {'label':'Conserved allocation','detail':'The independently bound hypothetical pool is split under complete equal ownership; no award is issued.'}]},
          'accounting':'disabled','earned':False})
    if admission is not None:
        by_category, length = admission
        for record in records:
            selected=by_category[record['category']['id']]['selection']
            explanation=record['valuation']['explanation']
            explanation.extend([
                {'label':'Submission priority', 'detail':f"Synthetic exact admission ordinal {selected['admittedFrom']}; checker completion does not select priority."},
                {'label':'Verification', 'detail':f"Synthetic independent verification ordinal {selected['verificationTimes'][0]}; recognition is still conditional on verification."}])
            if record['category']['id']=='E01':
                explanation.append({'label':'Normalized proof length', 'detail':f"{length['baselineChars']} to {length['candidateChars']} characters; {length['savedChars']} characters saved, using the frozen Lean length metric. Illustrative comparison only."})
    jr.need(len(records)==len(jr.CATEGORIES) and {r['category']['id'] for r in records}==jr.CATEGORIES,'incomplete expansion record set')
    return records


def same_authorization(left,right):
    # PostgreSQL may serialize timestamptz in the session timezone; compare
    # the exact instant, not the presentation offset.
    if not isinstance(left,dict) or not isinstance(right,dict): return False
    a,b=dict(left),dict(right)
    x,y=a.pop('expires_at',None),b.pop('expires_at',None)
    return a==b and x is not None and y is not None and datetime.fromisoformat(x.replace('Z','+00:00'))==datetime.fromisoformat(y.replace('Z','+00:00'))


class MixedExpansionReconciler:
    """Independent retained-input replay before each certificate, no write API.

    The native review's opening cut is static; no new correction cut is accepted
    without independently retained successor input. The existing journal remains
    authoritative. No production trust is created by this callback.
    """
    def __init__(self,exporter,retained,incumbents,opening_totals,opening_movements):
        self.exporter=exporter;self.retained=retained;self.incumbents=incumbents
        self.opening_totals=dict(opening_totals);self.opening_movements={m['digest']:m for m in opening_movements}
    def __call__(self,sources,cut):
        export=self.exporter()
        audit=jr.verify_export(export,self.retained,opening_incumbents=self.incumbents,opening_totals=self.opening_totals)
        jr.need(export['fenced'] is True and export['activeCut'] in self.retained,'expansion custody withdrawn')
        by_movement={r['movementDigest']:r for r in export['movements']}
        jr.need(len(by_movement)==len(export['movements'])==audit['movementCount'],'nonunique expansion export')
        if not cut['base_generation']:
            jr.need({r['movement_digest'] for r in sources}==set(by_movement)|set(self.opening_movements), 'mixed opening cut omits or adds a movement')
        def exact_expansion(row,value):
            bound=by_movement.get(row['movement_digest'])
            jr.need(bound is not None and row['sequence']==bound['sequence'] and row['valuation_digest']==bound['valuationDigest']
                and row['payload']==bound['payload'] and same_authorization(row['authorization'],bound['authorization'])
                and row['previous_movement_digest']==bound['previousMovementDigest'] and row['scorer_previous']==bound['scorerPrevious']
                and row['work_id']==bound['workId'] and row['purpose_id']==bound['purposeId']
                and row['expiry_passed_at_recording'] is False and jr.exact_json(bound['payload'])==value,'publication expansion movement differs from independent replay')
            return value['amountMinor']
        for row in sources:
            if row['purpose_id']==jr.PURPOSE: exact_expansion(row,json.loads(row['payload']))
            else:
                opening=self.opening_movements.get(row['movement_digest'])
                jr.need(opening is not None and row['payload']==opening['payload'] and row['valuation_digest']==opening['valuationDigest'], 'incumbent changed after fence')
        return exact_expansion


def append_expansion(pub,scratch,node,records,benchmark,mathematics,opening_totals):
    """After frozen originals have been independently published, extend their
    journal with 45 new originals. Re-epoch to an exact mixed record manifest.
    The incumbent fence intentionally stays active throughout the review.
    """
    from shadow_publication import reconciler
    from records import encode
    db=pub.db
    for name in ('046_recognition_expansion_journal_shadow.sql','047_recognition_expansion_publication_shadow.sql'):
        db.psql('-c',f"set {WRITER}.mode='shadow'",'-f',MIGRATIONS/name,timeout=90)
    census=json.loads(db.call(CUSTODIAN,WRITER,'expansion_incumbents',()))
    # Owner read only in this fresh fixture cluster. The custodian census pins
    # the complete lineage and the already certified frozen movement set.
    committed=json.loads(db.psql('-c',f"select coalesce(jsonb_agg(jsonb_build_object('digest',m.digest,'workId',m.work_id,'purposeId',m.purpose_id,'valuationDigest',v.digest,'payload',v.payload) order by m.sequence),'[]'::jsonb) from {WRITER}.movements m join {WRITER}.valuations v on v.digest=m.valuation_digest"))
    bindings=normalized_opening(census,committed,benchmark,mathematics)
    prior_file=scratch/'expansion-opening-prior.json'
    prior_file.write_text(jr.canonical([item['prior'] for item in bindings]))
    admission_file=scratch/'expansion-native-admission.json'
    bundle=json.loads(subprocess.run([str(node),str(ROOT/'tests/fixtures/recognition-expansion-journal.mjs'),'native',str(prior_file),str(admission_file)],
        cwd=ROOT,env={'PATH':os.defpath},check=True,capture_output=True,text=True,timeout=60).stdout)
    verified=jr.verify_bundle(bundle);wire=jr.exact_json(bundle['wire']);p=verified['policy']
    admission=verify_native_admission_audit(bundle,verified,json.loads(admission_file.read_text()))
    jr.need(verified['total']==13500 and len(verified['entries'])==45,'unexpected expansion fixture result')
    coverage=jr.coverage_input(incumbents=bindings)
    registered=call_large(db,CUSTODIAN,'register_expansion_policy',(wire['policyWire'],wire['registryWire'],jr.canonical(wire['approval']),jr.fact(wire['approval'],'expansion-calibration')))
    jr.need(registered==jr.digest(p),'expansion policy registration changed')
    jr.need(db.call(CUSTODIAN,WRITER,'register_expansion_publication_rates',(registered,))==registered,'publication rate registration changed')
    generation=int(call_large(db,CUSTODIAN,'activate_expansion_cut',(bundle['wire'],bundle['digest'],coverage['wire'],coverage['digest'])))
    jr.need(generation>0,'expansion cut not activated')
    expected=Counter(opening_totals)
    expires=(datetime.now(timezone.utc)+timedelta(minutes=5)).isoformat()
    for e in verified['entries'].values():
        v=e['valuation'];digest=e['valuationDigest'];event='fixture:expanded-'+digest
        jr.need(pub.record_valuation(jr.canonical(v),digest)['status']=='valuation_recorded','expansion valuation not recorded')
        jr.need(pub.authorize(event,digest,'complete','clear',expires,evidence_digest=e['accountingReceiptDigest'])['status']=='authorization_recorded','expansion authorization not recorded')
        jr.need(pub.apply(event)['status']=='hypothetical_recorded','expansion movement not recorded')
        for a in v['allocations']: expected[a['beneficiaryId']]+=a['minor']
    projected=pub.project()
    jr.need(projected['status']=='ok' and projected['projected']==45,'expansion outbox coverage mismatch')
    exporter=lambda:json.loads(db.call(RECONCILER,WRITER,'expansion_journal_export',()))
    retained={bundle['digest']:{'input':bundle,'coverage':coverage}}
    audit=jr.verify_export(exporter(),retained,opening_incumbents=census,opening_totals=opening_totals)
    jr.need(audit['balances']==dict(expected),'mixed total differs from independently derived opening and expansion amounts')
    pub.expansion_reconciler=MixedExpansionReconciler(exporter,retained,census,opening_totals,committed)
    # No policy alias: the publication verifier knows each actual rule ID.
    for category in jr.CATEGORIES:
        pub.policies[('lts-expansion-shadow',p['revision'],registered,'expansion-'+category.lower()+'-v1')]=jr.BANDS
    pub.policy_digests.add(registered)
    # The names come from a sealed static catalogue, not arbitrary source text.
    names=json.loads((ROOT/'lib/recognition/expansion/public-category-names.json').read_text())
    all_records=records+make_records(verified,datetime.now(timezone.utc).isoformat(timespec='seconds').replace('+00:00','Z'),names,admission)
    jr.need(len({r['id'] for r in all_records})==len(all_records),'duplicate public record')
    pub.manifest=hashlib.sha256(encode(all_records).encode()).hexdigest()
    members=json.dumps(sorted(pub.actors),separators=(',',':'))
    pub.scope=jr.hash_text(f'local-shadow-publication:{pub.manifest}:{pub.policy_digest}:{members}')
    pub.authority=jr.hash_text(f'disposable-local-custody:{pub.scope}')
    pub.epoch=int(pub.control('advance_epoch',(pub.scope,pub.epoch+1,pub.authority)))
    pub.save_floor(pub.epoch);pub.previous=None
    sealed=pub.control('pin_publication_policies',(pub.epoch,pub.scope,pub.policy_digest,json.dumps(sorted(pub.policy_digests)),pub.authority))
    jr.need(sealed==reconciler.policy_set_digest(pub.policy_digest,pub.policy_digests),'mixed policy set changed')
    jr.need(pub.renew(),'mixed publication withheld')
    totals=pub.read('leaderboard',(None,None,None,None,100))
    jr.need(totals['status']=='available' and totals['earned'] is False and {r['beneficiary_id']:r['amount_minor'] for r in totals['items']}==dict(expected),'published mixed totals mismatch')
    # Scratch evidence only; never expose raw receipts through the native reader.
    (scratch/'expansion-native-result.json').write_text(json.dumps({'earned':False,'fenced':True,'openingMovements':len(committed),
        'expansionMovements':45,'directCategories':sorted({r['category']['id'] for r in all_records if r['valuation'] and r['status']=='recognized'}),
        'balances':dict(expected),'totalMinor':sum(expected.values()),'publicationEpoch':pub.epoch,'scope':pub.scope},indent=2)+'\n')
    return all_records,45
