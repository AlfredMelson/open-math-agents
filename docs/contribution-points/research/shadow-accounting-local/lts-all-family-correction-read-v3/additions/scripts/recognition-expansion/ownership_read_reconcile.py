"""Independent *private* read rehearsal, not a native publication certificate.
Every original must be retained independently; exact correction authorization,
projection and receipt audit from the 056 test remains a prerequisite.
"""
from collections import defaultdict
from datetime import datetime, timezone
import json, re
import journal_reconcile as jr
from settlement_continuity import unique_by
from rotating_reconcile import retained_valuation
from all_family_correction_preflight import FAMILIES, allocations

SCHEMA='lts.recognition.ownership-read-rehearsal.v1'
MAX=2**53-1

def value(v,d):
    return {**{k:v[k] for k in ('amountMinor','band','policyRevision','policyDigest','evidenceDigest','ruleId')},
            'resultDigest':d,'allocations':[{'beneficiaryId':x['beneficiaryId'],'minor':x['minor']} for x in v['allocations']]}

def check_shares(v):
    jr.need(type(v['amountMinor']) is int and 0<v['amountMinor']<=MAX and v['allocations']==allocations(v,[a['beneficiaryId'] for a in v['allocations']]),'read shares differ')

def expected_snapshot(entries,expected,export,registry,bindings,checkpoint):
    """Use independently retained *original* cuts and projected journal export.
    Caller must independently qualify all receipt signatures / origins / deltas
    (the inherited settlement and ownership writer audits do this in the live test).
    """
    jr.need(jr.is_digest(checkpoint) and jr.is_digest(export['active_cut']),'unavailable private custody')
    origins=unique_by(export['origins'],lambda x:x['valuation_digest'],'duplicate origin')
    entries=unique_by(entries,lambda x:x['valuationDigest'],'duplicate retained original')
    reservations=unique_by(export['reserved_entries'],lambda x:x['valuation_digest'],'duplicate reservation')
    moves=unique_by(export['movements'],lambda x:x['digest'],'duplicate movement')
    outbox=unique_by(export['outbox'],lambda x:x['movement_digest'],'duplicate outbox')
    regs=unique_by(registry,lambda x:x['original_movement'],'duplicate correction parent')
    binds=unique_by(bindings,lambda x:x['authorization_id'],'duplicate authorization')
    original_binds=unique_by(export['bound_authorizations'],lambda x:x['authorization_id'],'duplicate original authorization')
    successors=unique_by([m for m in moves.values() if m['previous_movement_digest'] is not None],lambda x:x['previous_movement_digest'],'competing correction')
    jr.need(1<=len(entries)<=256 and set(entries)==set(expected)==set(origins)==set(reservations),'incomplete original census')
    jr.need(len({e['workId'] for e in entries.values()})==len(entries) and {e['purposeId'] for e in entries.values()}==set(FAMILIES),'ambiguous work or missing family')
    jr.need(set(outbox)==set(moves) and all(x['projected_at'] is not None and x['movement_sequence']==moves[d]['sequence'] for d,x in outbox.items()),'unprojected or orphan movement')
    jr.need(set(regs)==set(successors) and len({r['digest'] for r in regs.values()})==len(regs),'pending or unbound correction')
    jr.need(all(b['revision_digest'] in {r['digest'] for r in regs.values()} for b in binds.values()),'orphan revision authorization')
    used=set();balances=defaultdict(int);activity={};records=[]
    for d,e in sorted(entries.items(),key=lambda x:x[1]['workId']):
        reservation=reservations[d];origin=origins[d];m=moves[origin['movement_digest']];a=m['authorization'];w=e['workId'];p=e['purposeId'];cut=reservation['cut_digest'];md=m['digest']
        target=e.get('selection',{}).get('targetId');jr.need(isinstance(target,str) and re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.:'-]{0,159}",target) is not None,'unbound target')
        jr.need(reservation['entry']==e and origin['work_id']==w and origin['achievement_digest']==e['effectDigest'] and jr.is_digest(cut) and jr.is_digest(e['sourceDigest']),'original reservation differs')
        jr.need((m['work_id'],m['purpose_id'],m['valuation_digest'])==(w,p,d) and m['previous_movement_digest'] is m['scorer_previous'] is a['previous_movement_digest'] is None,'original lineage differs')
        jr.need(a['valuation_digest']==d and a['evidence_digest']==e['accountingDigest']==expected[d]['accountingDigest'] and (a['coverage'],a['overlap'])==('complete','clear') and original_binds.get(a['id'])=={'cut_digest':cut,'valuation_digest':d,'authorization_id':a['id']},'original authorization differs')
        units=sorted(u['unit_digest'] for u in export['units'] if u['achievement_digest']==e['effectDigest'])
        reserved_units=sorted(u['unit_digest'] for u in export['reserved_units'] if (u['cut_digest'],u['valuation_digest'])==(cut,d))
        jr.need(units==reserved_units==e['units'] and len(units)>0 and len(units)==len(set(units)),'unit reservation differs')
        v=retained_valuation(m['payload'],expected[d]['payload'],d,p);check_shares(v)
        jr.need((v['workId'],v['purposeId'],v['policyDigest'])==(w,p,e['policyDigest']),'original value scope differs')
        jr.need(md not in used,'duplicate original movement');used.add(md)
        current=value(v,d);history=[{'movementDigest':md,'previousMovementDigest':None,'revisionDigest':None,'valuation':current}]
        old_shares={s['beneficiaryId']:s['minor'] for s in v['allocations']}
        activity.update({(m['sequence'],k):n for k,n in old_shares.items()})
        if md in successors:
            n=successors[md];r=regs[md];aa=n['authorization'];nd=n['valuation_digest'];nm=n['digest'];rd=r['digest']
            jr.need(nm not in used and n['sequence']>m['sequence'] and (n['work_id'],n['purpose_id'],n['scorer_previous'])==(w,p,md) and nm not in successors,'correction lineage differs')
            jr.need((r['work_id'],r['purpose_id'],r['original_valuation'],r['valuation_digest'],r['payload'])==(w,p,d,nd,n['payload']) and jr.hash_text(r['wire'])==rd,'correction registry differs')
            jr.need((aa['valuation_digest'],aa['evidence_digest'],aa['previous_movement_digest'])==(nd,r['accounting_digest'],md) and r['accounting_digest']==jr.digest(['lts.recognition.ownership-accounting.v1',rd,nd]) and (aa['coverage'],aa['overlap'])==('complete','clear') and binds.get(aa['id'])=={'authorization_id':aa['id'],'revision_digest':rd},'correction authorization differs')
            nv=retained_valuation(n['payload'],r['payload'],nd,p);check_shares(nv)
            jr.need({k:x for k,x in nv.items() if k not in ('allocations','evidenceDigest')}=={k:x for k,x in v.items() if k not in ('allocations','evidenceDigest')},'economic correction unsupported')
            packet=jr.exact_json(r['wire']);h=packet['custody']['body'];review=packet['review']['body'];plan=packet['result']['plan']
            jr.need(h=={'schema':'lts.recognition.ownership-opening.v1','mode':'synthetic-shadow-only','workId':w,'purposeId':p,'effectDigest':e['effectDigest'],'policyDigest':e['policyDigest'],'sourceDigest':e['sourceDigest'],'sourceCutDigest':cut,'originalMovementDigest':md,'previousMovementDigest':md,'originalValuationDigest':d,'previousValuationDigest':d,'units':e['units'],'complete':True,'earned':False},'revision original binding differs')
            jr.need(plan['candidateDigest']==nd and plan['candidateWire']==n['payload'] and plan['previousMovementDigest']==md and plan['earned'] is False and plan['postingAuthorized'] is False and packet['result']['planDigest']==jr.digest(plan),'revision plan differs')
            jr.need(nv['evidenceDigest']==jr.digest(['lts.recognition.ownership-revision-evidence.v1',jr.digest(h),jr.fact(packet['custody'],'all-family-ownership-head'),jr.fact(packet['review'],'all-family-ownership-review')]),'revision evidence differs')
            jr.need(nv['allocations']==allocations(v,review['beneficiaries']) and nv['allocations']!=v['allocations'],'revision allocation differs')
            current=value(nv,nd);history.append({'movementDigest':nm,'previousMovementDigest':md,'revisionDigest':rd,'valuation':current});used.add(nm)
            new_shares={x['beneficiaryId']:x['minor'] for x in nv['allocations']}
            activity.update({(n['sequence'],k):new_shares.get(k,0)-old_shares.get(k,0) for k in old_shares.keys()|new_shares.keys() if new_shares.get(k,0)!=old_shares.get(k,0)})
        at=datetime.fromisoformat(outbox[md]['recorded_at'].replace('Z','+00:00'));jr.need(at.tzinfo is not None,'invalid original time')
        records.append({'workId':w,'purposeId':p,'targetId':target,'sourceCutDigest':cut,'effectDigest':e['effectDigest'],'sourceDigest':e['sourceDigest'],'capturedAt':at.astimezone(timezone.utc).isoformat(timespec='seconds').replace('+00:00','Z'),'status':'corrected' if len(history)>1 else 'recognized','current':current,'history':history,'earned':False})
        for s in current['allocations']:balances[s['beneficiaryId']]+=s['minor']
    jr.need(set(moves)==used,'unaccounted movement')
    actual=unique_by(export['activity'],lambda x:(x['movement_sequence'],x['beneficiary_id']),'duplicate projection activity')
    jr.need({k:x['delta_minor'] for k,x in actual.items()}==activity,'projection activity differs')
    totals=unique_by(export['totals'],lambda x:x['beneficiary_id'],'duplicate projected total')
    jr.need(all(type(x['amount_minor']) is int and x['amount_minor']>=0 for x in totals.values()) and dict(balances)=={k:x['amount_minor'] for k,x in totals.items() if x['amount_minor']},'projection totals differ')
    total=sum(balances.values());jr.need(0<total<=MAX,'unsafe read total')
    return {'schema':SCHEMA,'activeCut':export['active_cut'],'journalDigest':checkpoint,'records':records,'balances':dict(balances),'totalMinor':total,'earned':False,'publicationAuthorized':False}

def verify_candidate(candidate,expected):
    # Strict JSON equality including types (Python bool == 0 would otherwise
    # allow a corrupted integer/boolean to stand in for the exact wire).
    jr.need(jr.canonical(candidate)==jr.canonical(expected),'private read differs from independent journal reconstruction')
    return candidate

def scoped_records(snapshot,*,work=None,current_actor=None,historical_actor=None,target=None):
    """Separate current-credit scope from historical involvement. This is a
    local projection helper, NOT an authenticated or public endpoint."""
    jr.need(sum(x is not None for x in (work,current_actor,historical_actor,target))<=1,'ambiguous read scope')
    rows=snapshot['records'];predicate=lambda v,a:any(s['beneficiaryId']==a for s in v['allocations'])
    if work is not None:return [r for r in rows if r['workId']==work]
    if target is not None:return [r for r in rows if r['targetId']==target]
    if current_actor is not None:return [r for r in rows if predicate(r['current'],current_actor)]
    if historical_actor is not None:return [r for r in rows if any(predicate(h['valuation'],historical_actor) for h in r['history'])]
    return list(rows)
