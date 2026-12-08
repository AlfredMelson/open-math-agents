"""Independent private post-replay read oracle. No publication or writer authority."""
from copy import deepcopy
from collections import defaultdict
from datetime import datetime, timezone
import json
import journal_reconcile as jr
import e01_atomic_reconcile as atomic
from ownership_read_reconcile import value, scoped_records

SCHEMA='lts.recognition.e01-replay-read-rehearsal.v1'

def read_retained_wire(wire):
    # The frozen E02 and mathematical writers use compact insertion-order
    # JSON, not sorted canonical JSON. The earlier opening audit verified
    # their exact bytes and digests; atomic.verify_posted requires the same
    # bytes after replay. Do not silently normalize duplicate fields.
    def fields(pairs):
        jr.need(len(dict(pairs))==len(pairs),'duplicate retained valuation field')
        return dict(pairs)
    def invalid(_):raise ValueError('noninteger retained valuation')
    return json.loads(wire,object_pairs_hook=fields,parse_float=invalid,parse_constant=invalid)


def expected_snapshot(opening,before,after,packet,permit,items,receipt,bundle,checkpoint):
    p=packet['plan']; need=jr.need
    need(jr.is_digest(checkpoint) and opening['schema']=='lts.recognition.ownership-read-rehearsal.v1'
         and opening['journalDigest']==p['journalDigest'] and opening['activeCut']==p['activeCut']
         and jr.digest(opening)==p['snapshotDigest']==packet['custody']['body']['snapshotDigest']
         and opening['totalMinor']==p['globalBeforeMinor'] and opening['earned'] is False
         and opening['publicationAuthorized'] is False,'opening snapshot differs')
    need(jr.hash_text(bundle['wire'])==bundle['digest']==p['marginalCutDigest'],'marginal source differs')
    target=jr.exact_json(bundle['wire'])['frontier']['body']['targetId']
    atomic.verify_posted(before,after,packet,permit,items,receipt)
    originals=atomic.unique(opening['records'],lambda r:r['workId'],'duplicate opening record')
    records=deepcopy(originals)
    movements=atomic.unique(after['movements'],lambda m:m['digest'],'duplicate movement')
    outbox=atomic.unique(after['outbox'],lambda o:o['movement_digest'],'duplicate outbox')
    seen=set()
    for r in records.values():
        need(r['earned'] is False and 1<=len(r['history'])<=2 and r['current']==r['history'][-1]['valuation'],'opening head differs')
        parent=None
        for h in r['history']:
            md=h['movementDigest']; m=movements[md]
            need(md not in seen and (m['work_id'],m['purpose_id'])==(r['workId'],r['purposeId'])
                 and parent==h['previousMovementDigest']==m['previous_movement_digest']
                 and value(read_retained_wire(m['payload']),h['valuation']['resultDigest'])==h['valuation'],'opening movement differs')
            seen.add(md);parent=md
    need(seen=={m['digest'] for m in before['movements']},'opening movement census differs')
    for i in sorted(items,key=lambda i:i['ordinal']):
        row=i['row_doc']; work=row['workId']; old=records.get(work)
        need((old is not None)==(row['beforeMinor']>0),'opening scope differs')
        if old is not None:
            need((old['purposeId'],old['targetId'],old['effectDigest'],old['sourceDigest'])==(atomic.PURPOSE,target,row['effectDigest'],row['sourceDigest'])
                 and old['current']['amountMinor']==row['beforeMinor'] and old['current']['resultDigest']==row['headValuation']
                 and old['history'][0]['movementDigest']==row['originalMovement'] and old['history'][-1]['movementDigest']==row['headMovement']
                 and old['current']['allocations']==[{k:a[k] for k in ('beneficiaryId','minor')} for a in row['beforeAllocations']],'opening scope differs')
        if i['movement_digest'] is None:continue
        md=i['movement_digest'];m=movements[md];v=jr.exact_json(m['payload']);current=value(v,m['valuation_digest'])
        need(md not in seen and current['amountMinor']==row['afterMinor'] and current['allocations']==[{k:a[k] for k in ('beneficiaryId','minor')} for a in row['afterAllocations']],'current value differs')
        h={'movementDigest':md,'previousMovementDigest':row['headMovement'],'revisionDigest':jr.digest(packet),'valuation':current}
        if old is not None:
            old['history'].append(h);old.update(current=current,status='reversed' if row['action']=='reverse' else 'corrected')
        else:
            at=datetime.fromisoformat(outbox[md]['recorded_at'].replace('Z','+00:00'));need(at.tzinfo is not None,'missing replay posting time')
            need(row['action']=='open' and current['amountMinor']>0,'invalid replay root')
            records[work]={'workId':work,'purposeId':atomic.PURPOSE,'targetId':target,'sourceCutDigest':p['marginalCutDigest'],
              'effectDigest':row['effectDigest'],'sourceDigest':row['sourceDigest'],'capturedAt':at.astimezone(timezone.utc).isoformat(timespec='seconds').replace('+00:00','Z'),
              'status':'recognized','current':current,'history':[h],'earned':False}
        seen.add(md)
    need(seen==set(movements) and len(records)==len(originals)+p['newlyPositive'],'closing movement census differs')
    final=sorted(records.values(),key=lambda r:r['workId']);balances=defaultdict(int);total=0
    for r in final:
        v=r['current']; total+=jr.integer(v['amountMinor']);need(sum(a['minor'] for a in v['allocations'])==v['amountMinor'],'nonconserving record')
        for a in v['allocations']:balances[a['beneficiaryId']]+=jr.integer(a['minor'],1)
    need(dict(balances)==p['proposedBalances'] and total==p['globalAfterMinor']==sum(balances.values()),'closing read totals differ')
    scope={'admissionDigest':jr.digest(packet),'planDigest':packet['planDigest'],'permitId':permit,'scopeDigest':p['scopeDigest'],
           'marginalCutDigest':p['marginalCutDigest'],'reviewDigest':p['reviewDigest'],'rows':deepcopy(p['rows'])}
    return {'schema':SCHEMA,'activeCut':p['activeCut'],'journalDigest':checkpoint,'records':final,'replay':scope,
            'balances':dict(balances),'totalMinor':total,'earned':False,'publicationAuthorized':False}

def verify_candidate(candidate,expected):
    jr.need(jr.canonical(candidate)==jr.canonical(expected),'replay read differs from independent reconstruction')
    return candidate
