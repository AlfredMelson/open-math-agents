"""Independent exact post-batch reconciliation. No database or signing authority."""
from collections import defaultdict
import json
from journal_reconcile import canonical, digest, hash_text, need, is_digest, integer

PURPOSE='e01:marginal-shortening-shadow'
ACTIONS={'open','revise','reverse'}


def expected_items(packet, permit):
    p=packet['plan']; admission=digest(packet); plan=digest(p)
    need(packet['planDigest']==plan and packet['postingAuthorized'] is False and p['postingAuthorized'] is False and packet['earned'] is False and p['earned'] is False,'unqualified admission shape')
    need(isinstance(permit,str) and permit and len(permit)<=160,'invalid permit')
    rows=p['rows'];need(1<=len(rows)<=128,'scope bound')
    need(len({r['workId'] for r in rows})==len(rows) and len({r['effectDigest'] for r in rows})==len(rows),'duplicate scope work')
    need([r['ordinal'] for r in rows]==list(range(1,len(rows)+1)),'scope ordinal differs')
    units=[r['afterUnit'] for r in rows if r['afterUnit'] is not None];need(len(units)==len(set(units)),'duplicate effective reservation')
    need(sum(r['beforeMinor'] for r in rows)==p['originalMinor'] and sum(r['afterMinor'] for r in rows)==p['proposedMinor'],'scope totals differ')
    need(p['globalBeforeMinor']-p['originalMinor']+p['proposedMinor']==p['globalAfterMinor']==sum(p['proposedBalances'].values()),'global totals differ')
    result=[]
    for r in rows:
        work=r['workId'];parent=r['headMovement'];unit=r['afterUnit'];amount=integer(r['afterMinor']);before=integer(r['beforeMinor'])
        need((unit is None)==(amount==0) and (parent is None)==(before==0),'root or interval differs')
        old={a['beneficiaryId']:a['minor'] for a in r['beforeAllocations']};new={a['beneficiaryId']:a['minor'] for a in r['afterAllocations']}
        need(len(old)==len(r['beforeAllocations']) and len(new)==len(r['afterAllocations']) and sum(old.values())==before and sum(new.values())==amount and all(type(n) is int and n>0 for n in list(old.values())+list(new.values())),'allocation census differs')
        changes=[{'beneficiaryId':a,'entitlementId':digest(['lts.expansion.entitlement.v1',work,a]),'minorDelta':new.get(a,0)-old.get(a,0)} for a in sorted(set(old)|set(new)) if new.get(a,0)!=old.get(a,0)]
        need(changes==r['deltas'],'delta differs')
        action='reverse' if before and not amount else 'open' if amount and not before else 'revise' if before and amount and (before!=amount or r['beforeInterval']!=r['afterInterval']) else 'retain' if before else 'zero'
        need(action==r['action'],'action differs')
        value=raw=auth=account=movement=None
        if action in ACTIONS:
            v={'policyId':'lts-e01-marginal-shadow','policyRevision':'fixture-e01-marginal-v1','policyDigest':p['policyDigest'],'ruleId':'e01-marginal-cumulative-v1','workId':work,'purposeId':PURPOSE,'band':'marginal','amountMinor':amount,'evidenceDigest':digest(['lts.e01.replay-evidence.v1',plan,r['effectDigest'],parent,p['reviewDigest']]),'achievementDigest':r['effectDigest'],'newUnits':[] if unit is None else [unit],'allocations':r['afterAllocations']}
            raw=canonical(v);value=hash_text(raw);auth='e01-replay:'+value;account=digest(['lts.e01.replay-accounting.v1',admission,permit,value]);movement=hash_text(json.dumps(['automated-shadow-v1',auth,value,parent],ensure_ascii=False))
        result.append({'admission_digest':admission,'work_id':work,'ordinal':r['ordinal'],'row_doc':r,'effective_unit':unit,'valuation_digest':value,'payload':raw,'authorization_id':auth,'accounting_digest':account,'movement_digest':movement})
    return result


def unique(rows,key,why):
    out={}
    for r in rows:
        k=key(r);need(k not in out,why);out[k]=r
    return out


def verify_posted(before,after,packet,permit,items,receipt):
    p=packet['plan'];expected=expected_items(packet,permit);need(sorted(items,key=lambda r:r['ordinal'])==expected,'effective reservation or payload metadata differs')
    changed=[i for i in expected if i['valuation_digest'] is not None]
    need(receipt=={'status':'hypothetical_batch_recorded','admissionDigest':digest(packet),'planDigest':p_digest(packet),'permitId':permit,'movementCount':len(changed),'globalMinor':p['globalAfterMinor'],'balances':p['proposedBalances'],'earned':False,'publicationAuthorized':False},'batch receipt differs')
    old=unique(before['movements'],lambda m:m['digest'],'duplicate opening movement');new=unique(after['movements'],lambda m:m['digest'],'duplicate closing movement')
    need(set(new)==set(old)|{i['movement_digest'] for i in changed} and all(new[k]==v for k,v in old.items()),'journal membership or original history changed')
    for field in ('origins','units','overlap_links','priority_pins','reserved_entries','reserved_units','bound_authorizations'):
        need(sorted(map(canonical,before[field]))==sorted(map(canonical,after[field])),'historical reservation changed: '+field)
    need(before['active_cut']==after['active_cut']==p['activeCut'],'active cut differs')
    activity=unique(before['activity'],lambda r:(r['movement_sequence'],r['beneficiary_id']),'duplicate opening activity')
    outbox=unique(before['outbox'],lambda r:r['movement_digest'],'duplicate opening outbox')
    need(all(r['projected_at'] is not None for r in outbox.values()),'opening projection incomplete')
    seq=max((m['sequence'] for m in old.values()),default=0)
    for i in changed:
        r=i['row_doc'];m=new[i['movement_digest']];a=m['authorization'];need(m['sequence']>seq,'movement chronology differs');seq=m['sequence']
        need((m['work_id'],m['purpose_id'],m['valuation_digest'],m['payload'],m['previous_movement_digest'],m['scorer_previous'],m['authorization_id'])==(i['work_id'],PURPOSE,i['valuation_digest'],i['payload'],r['headMovement'],r['headMovement'],i['authorization_id']),'posted movement bytes or lineage differ')
        need((a['id'],a['valuation_digest'],a['evidence_digest'],a['coverage'],a['overlap'],a['previous_movement_digest'])==(i['authorization_id'],i['valuation_digest'],i['accounting_digest'],'complete','clear',r['headMovement']),'posted authorization differs')
        for d in r['deltas']:
            k=(m['sequence'],d['beneficiaryId']);need(k not in activity,'duplicate movement activity');activity[k]={'movement_sequence':k[0],'beneficiary_id':k[1],'delta_minor':d['minorDelta']}
    actual=unique(after['activity'],lambda r:(r['movement_sequence'],r['beneficiary_id']),'duplicate closing activity');need(actual==activity,'projection activity differs')
    obs=unique(after['outbox'],lambda r:r['movement_digest'],'duplicate closing outbox');need(set(obs)==set(new) and all(obs[k]==v for k,v in outbox.items()) and all(o['movement_sequence']==new[k]['sequence'] and o['projected_at'] is not None for k,o in obs.items()),'outbox coverage or membership differs')
    balances=defaultdict(int)
    for a in activity.values():balances[a['beneficiary_id']]+=a['delta_minor']
    balances={k:v for k,v in balances.items() if v};need(all(v>0 for v in balances.values()) and balances==p['proposedBalances'],'activity conservation differs')
    totals=unique(after['totals'],lambda r:r['beneficiary_id'],'duplicate closing balance');need({k:r['amount_minor'] for k,r in totals.items() if r['amount_minor']}==balances,'projected balances differ')
    heads={}
    for m in sorted(new.values(),key=lambda m:m['sequence']):
        k=(m['work_id'],m['purpose_id']);old_head=heads.get(k);need(m['previous_movement_digest']==(old_head['digest'] if old_head else None),'broken movement chain');heads[k]=m
    for i in expected:
        r=i['row_doc'];head=heads.get((r['workId'],PURPOSE));want=i['movement_digest'] or r['headMovement'];need((head['digest'] if head else None)==want,'scope current head differs')
        if head:
            val=json.loads(head['payload']);need(val['amountMinor']==r['afterMinor'] and val['allocations']==r['afterAllocations'] and val['newUnits']==([] if r['afterUnit'] is None else [r['afterUnit']]),'scope current value differs')
    return {'movements':len(new),'newEconomicMovements':len(changed),'scopeRows':len(expected),'effectiveIntervals':sum(i['effective_unit'] is not None for i in expected),'totalMinor':p['globalAfterMinor'],'earned':False,'publicationAuthorized':False}


def p_digest(packet):return digest(packet['plan'])
