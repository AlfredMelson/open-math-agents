"""Independent local 029 compatibility verifier; no write APIs, no production data.
The old ledger and new hypothetical journal stay separately reconciled. The
custodian must establish the true semantic work/unit mapping before sealing it.
"""
from collections import defaultdict
from journal_reconcile import need, integer, is_digest, unique_units, exact_json, canonical, digest, hash_text


def _index(rows, key):
    out = {key(r): r for r in rows}
    need(len(out) == len(rows), 'duplicate legacy rows')
    return out


def _original(opening):
    need(set(opening) == {'pool', 'events', 'entitlements'}, 'invalid legacy snapshot')
    p, events, shares = opening['pool'], opening['events'], opening['entitlements']
    need(0 < len(events) <= 4096 and 0 < len(shares) <= 64, 'legacy snapshot bound')
    need(set(p) == {'work_id','basis','id','original_amount'}, 'legacy pool fields')
    pair = (p['work_id'], p['basis'])
    need(all((r['work_id'], r['basis']) == pair for r in events + shares), 'legacy scope changed')
    _index(events, lambda e:e['id'])
    positions = [integer(e['position'],1) for e in events]
    need(positions == sorted(set(positions)), 'legacy events out of order')
    need(all(e['command']['id']==e['id'] and e['command']['kind']==e['kind'] and
             (e['command']['work_id'],e['command']['basis'])==pair and
             e['acknowledgment']['earned'] is False for e in events), 'legacy event binding differs')
    prepare = [e for e in events if e['kind']=='prepare']
    need(len(prepare)==1 and not any(e['kind']=='adjust' for e in events), 'legacy original pool not supported')
    opening_event=prepare[0]
    allocations={k:integer(v['original_amount'],1) for k,v in _index(shares,lambda x:x['beneficiary']).items()}
    need(p['id']==opening_event['id'] and opening_event['acknowledgment']['status']=='prepared_shadow' and
         opening_event['command']['allocations']==allocations and
         integer(opening_event['command']['amount'],1)==integer(p['original_amount'],1)==sum(allocations.values()), 'legacy amount or allocation mismatch')
    state=[e for e in events if e['kind'] in ('prepare','hold','release')][-1]
    need(state['acknowledgment']['status']=={'prepare':'prepared_shadow','hold':'held_shadow','release':'released_shadow'}[state['kind']], 'invalid legacy transition')
    return p, events, opening_event, state, allocations


def _validate_release(opening, release):
    p, events, prepare, state, _ = _original(opening)
    if release is None:return
    need(isinstance(release,dict) and set(release)=={'id','kind','work_id','basis','pool_id','predecessor','decision_id','policy_digest','clearance_id','authorization_id','execution_ref','authority_ref','reason'}, 'invalid protected release shape')
    need(release['kind']=='release' and state['kind']!='release' and release['id'] not in {e['id'] for e in events}, 'invalid protected release transition')
    def latest(kind):
        rows=[e for e in events if e['kind']==kind];need(bool(rows),'legacy approval missing');return rows[-1]
    dec,clear,permit = map(latest,('decision','clearance','authorization'))
    need((release['work_id'],release['basis'],release['pool_id'])==(p['work_id'],p['basis'],p['id']) and
         release['predecessor']==state['id'] and release['decision_id']==dec['id']==prepare['command']['decision_id'] and
         release['policy_digest']==dec['command']['policy_digest'] and release['clearance_id']==clear['id'] and
         release['authorization_id']==permit['id'] and release['execution_ref']==permit['command']['execution_ref'] and
         dec['acknowledgment']['status']=='decision_recorded' and dec['command']['disposition']=='eligible' and
         dec['command']['amount']==prepare['command']['amount'] and dec['command']['allocations']==prepare['command']['allocations'] and
         clear['command']['decision_id']==dec['id'] and clear['command']['complete'] is True and clear['command']['overlap']=='clear' and
         permit['command']['decision_id']==dec['id'] and permit['command']['enabled'] is True and
         (state['kind']!='hold' or clear['position']>state['position']),'protected release lacks exact original clearance')


def seal(snapshot, sources, mappings, cutoff, authority_digest):
    """Produce exact non-issuing wire from separately retained, reviewed inputs."""
    integer(cutoff,2);need(is_digest(authority_digest),'legacy authority missing')
    need(1<=len(snapshot)<=64 and sum(len(r['events']) for r in snapshot)<=4096,'legacy census bound')
    rows=_index(snapshot,lambda r:r['pool']['id']);origins=_index(sources,lambda r:r['sourceId']);maps=_index(mappings,lambda r:r['poolId'])
    need(set(rows)==set(origins)==set(maps),'incomplete legacy pool census')
    entries=[];works=set();effects=set();units=set();release_ids=set()
    all_event_ids=set()
    for row in rows.values():
        ids={e['id'] for e in row['events']};need(not ids&all_event_ids,'duplicate event across pools');all_event_ids|=ids
    for pool_id,opening in sorted(rows.items()):
        p,_,_,_,_=_original(opening);m=maps[pool_id];s=origins[pool_id]
        need(set(m)=={'poolId','workId','achievementDigest','newUnits','admissionOrdinal','release'} and set(s)=={'sourceKind','sourceId','sourceDigest'} and s['sourceKind']=='legacy029' and is_digest(s['sourceDigest']),'unbound legacy mapping')
        work=m['workId'];effect=m['achievementDigest'];us=unique_units(m['newUnits']);ordinal=integer(m['admissionOrdinal'],1,cutoff-1)
        import re
        need(re.fullmatch(r'[a-z][a-z0-9_-]{0,31}:[a-f0-9]{64}',work) is not None and is_digest(effect) and bool(us) and work not in works and effect not in effects and not units&us,'protected legacy effect or unit overlap')
        works.add(work);effects.add(effect);units|=us
        release=m['release'];_validate_release(opening,release)
        if release is not None:
            need(release['id'] not in (all_event_ids|release_ids),'duplicate protected release id');release_ids.add(release['id'])
        prior={'workId':work,'achievementDigest':effect,'newUnits':m['newUnits'],'basisDigest':digest(['lts.legacy.protected-basis.v1',opening,work,effect,m['newUnits'],ordinal])}
        entries.append({'opening':opening,'prior':prior,'sourceDigest':s['sourceDigest'],'admissionOrdinal':ordinal,'release':release})
    doc={'schema':'lts.legacy.protected-shadow.v1','mode':'synthetic-shadow-only','cutOrdinal':cutoff,'authorityDigest':authority_digest,'entries':entries,'earned':False}
    wire=canonical(doc);need(len(wire.encode())<=2097152,'legacy custody wire bound')
    return {'wire':wire,'digest':hash_text(wire)}


def read_plan(plan):
    need(hash_text(plan['wire'])==plan['digest'],'legacy custody bytes changed');doc=exact_json(plan['wire'])
    need(doc['schema']=='lts.legacy.protected-shadow.v1' and doc['mode']=='synthetic-shadow-only' and doc['earned'] is False,'not legacy shadow custody')
    entries=doc['entries'];sources=[{'sourceKind':'legacy029','sourceId':e['opening']['pool']['id'],'sourceDigest':e['sourceDigest']} for e in entries]
    mappings=[{'poolId':e['opening']['pool']['id'],'workId':e['prior']['workId'],'achievementDigest':e['prior']['achievementDigest'],'newUnits':e['prior']['newUnits'],'admissionOrdinal':e['admissionOrdinal'],'release':e['release']} for e in entries]
    need(seal([e['opening'] for e in entries],sources,mappings,doc['cutOrdinal'],doc['authorityDigest'])==plan,'legacy custody reconstruction differs')
    return doc


def prior_coverage(plan):
    doc=read_plan(plan)
    inc=[{'sourceKind':'legacy029','sourceId':e['opening']['pool']['id'],'sourceDigest':e['sourceDigest'],'prior':e['prior']} for e in doc['entries']]
    return sorted([i['prior'] for i in inc],key=lambda r:r['workId']),inc


def audit(plan,snapshot,outbox,unified_entries=(),*, projected=None):
    doc=read_plan(plan);rows=_index(snapshot,lambda r:r['pool']['id']);pinned=_index(doc['entries'],lambda e:e['opening']['pool']['id'])
    need(set(rows)==set(pinned),'legacy pool omitted or added')
    balances=defaultdict(int);unpaid=defaultdict(int);needed={};new_releases=0
    for pool_id,entry in pinned.items():
        opening=entry['opening'];now=rows[pool_id];p,old,_,old_state,shares=_original(opening)
        need(now['pool']==opening['pool'] and now['entitlements']==opening['entitlements'],'protected pool terms changed')
        events=now['events'];need(events[:len(old)]==old and len(events) in (len(old),len(old)+1),'legacy history rewritten or extra event')
        released=old_state['kind']=='release'
        if len(events)>len(old):
            add=events[-1];need(entry['release'] is not None and add['command']==entry['release'] and add['id']==entry['release']['id'] and add['kind']=='release' and add['acknowledgment']['status']=='released_shadow' and add['acknowledgment']['earned'] is False and integer(add['position'],1)>old[-1]['position'],'unsealed protected continuation')
            released=True;new_releases+=1
        for k,v in shares.items():(balances if released else unpaid)[k]+=v
        for e in events:
            if e['kind'] in ('prepare','hold','release','adjust'):
                need(e['id'] not in needed,'duplicate legacy accounting event');needed[e['id']]=(e['position'],p['work_id'],p['basis'])
    observed=_index(outbox,lambda r:r['id']);need({i:(r['position'],r['work_id'],r['basis']) for i,r in observed.items()}==needed,'legacy outbox census differs')
    units={u for e in pinned.values() for u in e['prior']['newUnits']};effects={e['prior']['achievementDigest'] for e in pinned.values()};works={e['prior']['workId'] for e in pinned.values()}|{e['opening']['pool']['work_id'] for e in pinned.values()}
    for e in unified_entries:
        need(e['workId'] not in works and e['effectDigest'] not in effects and not set(e['units'])&units,'cross-ledger double compensation')
    if projected is not None:
        need(projected==dict(balances),'legacy released projection differs from original allocations')
    return {'protectedPools':len(rows),'releasedMinor':sum(balances.values()),'outstandingMinor':sum(unpaid.values()),'releasedAllocations':dict(balances),'outstandingAllocations':dict(unpaid),'newReleases':new_releases,'earned':False}
