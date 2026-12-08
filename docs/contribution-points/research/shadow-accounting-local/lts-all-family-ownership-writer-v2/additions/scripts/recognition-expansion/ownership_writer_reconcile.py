"""Independent reconciliation of first ownership-only revision postings.
The independently verified opening journal and prepared plans are required.
No database writes, no real ownership or signature claims, no scoring change.
"""
from collections import defaultdict
import json
from journal_reconcile import canonical,digest,hash_text,need
from settlement_continuity import unique_by
from all_family_correction_preflight import FAMILIES,simulate


def expected_postings(opening,requests,retained):
    audit=simulate(opening,requests,retained);rows=[]
    for plan,packet in zip(audit['plans'],retained):
        wire=canonical(packet);rd=hash_text(wire);vd=plan['candidateDigest'];parent=plan['originalMovementDigest'];event='fixture:ownership-'+vd
        rows.append({'wire':wire,'digest':rd,'payload':plan['candidateWire'],'valuationDigest':vd,
            'accountingDigest':digest(['lts.recognition.ownership-accounting.v1',rd,vd]),'event':event,
            'movementDigest':hash_text(json.dumps(['automated-shadow-v1',event,vd,parent])),
            'workId':plan['workId'],'purposeId':plan['purposeId'],'previous':parent,'originalValuation':plan['originalValuationDigest'],'deltas':plan['deltas']})
    return audit,rows


def audit_posted(before,after,opening,requests,retained,registry,bindings,actual_deltas):
    expected,rows=expected_postings(opening,requests,retained)
    old=unique_by(before['movements'],lambda m:m['digest'],'duplicate opening movement')
    new=unique_by(after['movements'],lambda m:m['digest'],'duplicate closing movement')
    need(all(new.get(k)==v for k,v in old.items()),'original journal changed')
    need(set(new)-set(old)=={r['movementDigest'] for r in rows},'missing or extra correction movement')
    for k in ('origins','units','reserved_entries','reserved_units','bound_authorizations','priority_pins','overlap_links'):
        need(sorted(before[k],key=canonical)==sorted(after[k],key=canonical),'original '+k+' changed')
    need(before['active_cut']==after['active_cut'],'active cut changed')
    reg=unique_by(registry,lambda r:r['digest'],'duplicate custody')
    auths=unique_by(bindings,lambda r:r['authorization_id'],'duplicate authorization binding')
    need(set(reg)=={r['digest'] for r in rows},'custody census differs')
    # Expired/revoked permits may exist in addition to the successful one, but
    # must all bind to exactly one retained revision. No unbound extra permit.
    need(all(r['revision_digest'] in reg for r in auths.values()),'orphan authorization binding')
    activity=unique_by(before['activity'],lambda r:(r['movement_sequence'],r['beneficiary_id']),'duplicate old activity')
    delta_expected={};outbox=unique_by(after['outbox'],lambda r:r['movement_digest'],'duplicate outbox')
    need(set(outbox)==set(new) and all(r['projected_at'] is not None for r in outbox.values()),'outbox coverage or projection missing')
    old_outbox=unique_by(before['outbox'],lambda r:r['movement_digest'],'duplicate original outbox')
    need(set(old_outbox)==set(old) and all(outbox.get(k)==v for k,v in old_outbox.items()),'original outbox changed')
    need(len({r['sequence'] for r in new.values()})==len(new),'duplicate sequence')
    for r in rows:
        x=reg[r['digest']];m=new[r['movementDigest']];a=m['authorization'];seq=m['sequence']
        need(x=={'digest':r['digest'],'wire':r['wire'],'valuation_digest':r['valuationDigest'],'payload':r['payload'],'accounting_digest':r['accountingDigest'],'work_id':r['workId'],'purpose_id':r['purposeId'],'original_movement':r['previous'],'original_valuation':r['originalValuation']},'durable custody differs')
        need((m['work_id'],m['purpose_id'],m['valuation_digest'],m['payload'],m['previous_movement_digest'],m['scorer_previous'])==(r['workId'],r['purposeId'],r['valuationDigest'],r['payload'],r['previous'],r['previous']),'correction lineage or wire differs')
        need(a['id']==r['event'] and a['valuation_digest']==r['valuationDigest'] and a['evidence_digest']==r['accountingDigest'] and a['previous_movement_digest']==r['previous'] and a['coverage']=='complete' and a['overlap']=='clear' and auths.get(r['event'])=={'authorization_id':r['event'],'revision_digest':r['digest']},'correction authorization differs')
        need(seq>max(x['sequence'] for x in old.values()) and outbox[m['digest']]['movement_sequence']==seq,'correction sequence differs')
        for d in r['deltas']:
            act=d['beneficiaryId'];n=d['minorDelta'];key=(seq,act)
            need(key not in activity,'duplicate correction activity');activity[key]={'movement_sequence':seq,'beneficiary_id':act,'delta_minor':n}
            delta_expected[(m['digest'],act)]={'movement_digest':m['digest'],'beneficiary_id':act,'entitlement_id':d['entitlementId'],'delta_minor':n,'earned':False}
    actual=unique_by(after['activity'],lambda r:(r['movement_sequence'],r['beneficiary_id']),'duplicate closing activity')
    need(actual==activity,'projection activity differs')
    deltas=unique_by([d for d in actual_deltas if d['delta_minor']!=0],lambda r:(r['movement_digest'],r['beneficiary_id']),'duplicate journal delta')
    need(deltas==delta_expected,'journal correction deltas differ')
    totals=unique_by(after['totals'],lambda r:r['beneficiary_id'],'duplicate projected beneficiary')
    need(all(type(r['amount_minor']) is int and r['amount_minor']>=0 for r in totals.values()) and {k:r['amount_minor'] for k,r in totals.items() if r['amount_minor']}==expected['balances'],'projected balances differ')
    # Independently recompute from final heads, not only from delta totals.
    heads={}
    for m in sorted(new.values(),key=lambda m:m['sequence']):heads[(m['work_id'],m['purpose_id'])]=m
    net=defaultdict(int)
    for m in heads.values():
        for s in json.loads(m['payload'])['allocations']:net[s['beneficiaryId']]+=s['minor']
    need(dict(net)==expected['balances'] and sum(net.values())==opening['totalMinor'],'final-head total differs')
    return {'movements':len(new),'originals':len(old),'correctedWorks':len(rows),'totalMinor':sum(net.values()),'balances':dict(net),'earned':False,'publicationQualified':False}
