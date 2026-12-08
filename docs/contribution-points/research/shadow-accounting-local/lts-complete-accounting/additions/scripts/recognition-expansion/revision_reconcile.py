"""Independent arithmetic, exact wire and movement replay; synthetic shadow only.
Authenticating the Ed25519 evidence is the separately required custody step.
This module is not a scorer, authorizer or posting interface.
"""
from collections import defaultdict
from datetime import datetime
import json
from journal_reconcile import (need, canonical, digest, hash_text, exact_json, fact, unique_units,
                               verify_bundle, expected_entry, integer, is_digest, PURPOSE)


def verify_revisions(bundle, revisions, original_movement):
    verified = verify_bundle(bundle)
    need(len(verified['entries']) == 1, 'fixture original census differs')
    vd, entry = next(iter(verified['entries'].items()))
    old = entry['valuation']; current = old; parent = original_movement
    source = exact_json(bundle['wire']); cut = source['cut']
    packet = next(row['packet'] for row in source['packets'] if row['receiptDigest'] == entry['receiptDigest'])
    outcome = packet['outcome']['body']; receipt = entry['receiptDigest']
    prior_issuers = {source['approval']['issuer'], cut['issuer'], *(r['issuer'] for r in packet.values())}
    need(is_digest(parent), 'original movement missing')
    results = []; seen = set()
    for r in revisions:
        need(r['earned'] is False and r['postingAuthorized'] is False and hash_text(r['wire']) == r['digest'], 'revision wire changed')
        doc = exact_json(r['wire']); h = doc['head']; d = doc['decision']; body = d['body']
        need(set(doc) == {'schema','mode','head','decision','replacementPacket','replacementCut','invalidation','retainedUnits','valuation','earned'} and
             doc['schema'] == 'lts.expansion.revision.v1' and doc['mode'] == 'synthetic-shadow-only' and doc['earned'] is False, 'invalid revision document')
        hd = fact(h,'revision-head'); dd = fact(d,'revision-decision')
        need(current['amountMinor'] > 0 and h['body'] == {'mode':'synthetic-shadow-only','workId':old['workId'],'originalMovementDigest':original_movement,'previousMovementDigest':parent,'originalValuationDigest':vd,'previousValuationDigest':digest(current),'sourceCutDigest':fact(cut,'expansion-complete-cut'),'complete':True,'earned':False}, 'revision prior movement or scope changed')
        need(len(prior_issuers | {h['issuer'], d['issuer']}) == len(prior_issuers) + 2, 'revision custody roles overlap')
        need(set(body) == {'headDigest','originalPacketDigest','originalArtifactDigest','claimDigest','eventOrdinal','disposition','replacementPacketDigest','invalidationDigest','reasonDigest'} and
             body['headDigest'] == hd and body['originalPacketDigest'] == receipt and body['originalArtifactDigest'] == outcome['candidateArtifactDigest'] and body['claimDigest'] == outcome['claimDigest'] and body['eventOrdinal'] == outcome['eventOrdinal'] and is_digest(body['reasonDigest']), 'revision decision not bound to original admission')
        replacement_digest = invalidity_digest = None
        if body['disposition'] == 'correct-verified-value':
            p, c = doc['replacementPacket'], doc['replacementCut']
            need(p is not None and c is not None and doc['invalidation'] is None and body['invalidationDigest'] is None, 'replacement missing or invalidity mixed')
            pd = digest(['lts.expansion.packet.v1',p])
            need(body['replacementPacketDigest']==pd and c['body']['members']==[pd] and c['body']['complete'] is True and c['body']['prior']==[] and c['body']['unresolvedEffects']==[] and c['body']['unresolvedAchievements']==[] and c['body']['policyDigest']==old['policyDigest'] and c['body']['registryDigest']==digest(verified['registry']), 'replacement census changed')
            fact(c,'expansion-complete-cut')
            need(len({source['approval']['issuer'],c['issuer'],h['issuer'],d['issuer'],*(x['issuer'] for x in p.values())})==10,'replacement custody roles overlap')
            v = expected_entry(verified['policy'],verified['registry'],source['approval'],c,p)['valuation']
            need({k:v for k,v in outcome.items() if k not in ('frontierDigest','verificationDigest')}=={k:v for k,v in p['outcome']['body'].items() if k not in ('frontierDigest','verificationDigest')}, 'original submission changed')
            fields=('policyId','policyRevision','policyDigest','ruleId','workId','purposeId','achievementDigest')
            need(all(v[k]==old[k] for k in fields) and unique_units(v['newUnits'])<=unique_units(old['newUnits']) and v['amountMinor']<=old['amountMinor'], 'new value or original policy changed')
            units=v['newUnits']; amount=v['amountMinor']; allocations=v['allocations']; band=v['band']; replacement_digest=digest(v)
            need((amount,allocations)!=(current['amountMinor'],current['allocations']), 'no economic change')
        else:
            need(body['disposition']=='reverse-invalid-effect' and doc['replacementPacket'] is None and doc['replacementCut'] is None and body['replacementPacketDigest'] is None, 'invalid revision disposition')
            i=doc['invalidation']; invalidity_digest=fact(i,'revision-invalidity')
            need(body['invalidationDigest']==invalidity_digest and i['issuer'] not in prior_issuers|{h['issuer'],d['issuer']} and is_digest(i['body']['invalidityEvidenceDigest']) and i['body']=={'originalPacketDigest':receipt,'artifactDigest':outcome['candidateArtifactDigest'],'claimDigest':outcome['claimDigest'],'achievementDigest':old['achievementDigest'],'invalidityEvidenceDigest':i['body']['invalidityEvidenceDigest'],'conclusion':'verified-original-effect-invalid'}, 'invalidity witness changed')
            units=[];amount=0;allocations=[];band='reversed'
        v={**old,'amountMinor':amount,'allocations':allocations,'band':band,'evidenceDigest':digest(['lts.expansion.revision-evidence.v1',hd,dd,replacement_digest,invalidity_digest])}
        want=digest(v); accounting=digest(['lts.expansion.revision-accounting.v1',r['digest'],want])
        need(doc['retainedUnits']==units and doc['valuation']==v and r['payload']==canonical(v) and r['valuationDigest']==want and r['accountingDigest']==accounting and want not in seen,'independently recomputed revision differs')
        event='fixture:revision-'+want; move=hash_text(json.dumps(['automated-shadow-v1',event,want,parent]))
        need(r['event']==event and r['movement']==move and r['previous']==parent, 'revision movement lineage differs')
        results.append({'digest':r['digest'],'valuation':v,'payload':r['payload'],'valuationDigest':want,'accountingDigest':accounting,'previous':parent,'movement':move,'event':event});seen.add(want);parent=move;current=v
    return results


def audit_movements(original_bundle,revisions,original_movement,export,other_bundles=()):
    """Audit the full bounded synthetic journal (originals plus correction chain).
    All retained effects remain reserved, even after terminal zero.
    """
    rs=verify_revisions(original_bundle,revisions,original_movement)
    want={};origins={};units={}
    for b in (original_bundle,*other_bundles):
        for vd,e in verify_bundle(b)['entries'].items():
            v=e['valuation'];event='fixture:overlap-'+vd;m=hash_text(json.dumps(['automated-shadow-v1',event,vd,None]))
            need(vd not in want and v['achievementDigest'] not in origins and not set(v['newUnits']) & set(units), 'overlapping original effect')
            want[vd]={'valuation':v,'payload':canonical(v),'accountingDigest':e['accountingReceiptDigest'],'previous':None,'movement':m,'event':event}
            origins[v['achievementDigest']]={'achievement_digest':v['achievementDigest'],'work_id':v['workId'],'valuation_digest':vd,'movement_digest':m}
            units.update({u:v['achievementDigest'] for u in v['newUnits']})
    need(original_movement in {x['movement'] for x in want.values()},'original movement not retained')
    for r in rs:need(r['valuationDigest'] not in want,'duplicate revision valuation');want[r['valuationDigest']]=r
    out={o['movement_digest']:o for o in export['outbox']};moves=export['movements'];need(len(want)==len(moves)==len(out)==len(export['outbox']),'movement or outbox census differs')
    balances=defaultdict(int);activity={};heads={};seen=set();seq=0
    for m in sorted(moves,key=lambda x:x['sequence']):
        vd=m['valuation_digest'];need(vd in want and vd not in seen and integer(m['sequence'],1)>seq,'unexpected movement or sequence');seq=m['sequence'];seen.add(vd)
        w=want[vd];v=w['valuation'];a=m['authorization'];ob=out.get(w['movement']);prior=heads.get(v['workId']);parent=w['previous']
        need(m['payload']==w['payload'] and hash_text(m['payload'])==vd and (m['work_id'],m['purpose_id'])==(v['workId'],v['purposeId']) and m['digest']==w['movement'] and m['previous_movement_digest']==m['scorer_previous']==parent and (prior[0] if prior else None)==parent,'exact valuation or predecessor differs')
        need(a['id']==m['authorization_id']==w['event'] and a['valuation_digest']==vd and a['evidence_digest']==w['accountingDigest'] and a['previous_movement_digest']==parent and a['coverage']=='complete' and a['overlap']=='clear','authorization differs')
        need(ob is not None and ob['movement_sequence']==seq and ob['projected_at'] is not None and datetime.fromisoformat(ob['recorded_at'].replace('Z','+00:00'))<datetime.fromisoformat(a['expires_at'].replace('Z','+00:00')),'outbox or expiry differs')
        prev=prior[1] if prior else {};now={s['beneficiaryId']:s['minor'] for s in v['allocations']};need(sum(now.values())==v['amountMinor'],'allocation mismatch')
        for actor in set(prev)|set(now):
            delta=now.get(actor,0)-prev.get(actor,0)
            if delta:activity[(seq,actor)]=delta;balances[actor]+=delta;need(balances[actor]>=0,'negative balance')
        heads[v['workId']]=(m['digest'],now)
    need(len(export['origins'])==len(origins) and {r['achievement_digest']:r for r in export['origins']}==origins,'origin reservation lost')
    need(len(export['units'])==len(units) and {r['unit_digest']:r['achievement_digest'] for r in export['units']}==units,'unit reservation lost')
    need(len(export['activity'])==len(activity) and {(r['movement_sequence'],r['beneficiary_id']):r['delta_minor'] for r in export['activity']}==activity,'projection activity differs')
    nonzero={a:n for a,n in balances.items() if n};actual={r['beneficiary_id']:r['amount_minor'] for r in export['totals']}
    need(len(actual)==len(export['totals']) and {k:v for k,v in actual.items() if v}==nonzero and all(v>=0 for v in actual.values()),'projection balance differs')
    need(sum(nonzero.values())==sum(sum(now.values()) for _,now in heads.values()),'conservation differs')
    return {'movements':len(seen),'origins':len(origins),'units':len(units),'totalMinor':sum(nonzero.values()),'balances':nonzero,'earned':False}
