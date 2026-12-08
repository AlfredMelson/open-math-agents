"""Independent local replay of a drained, append-only sequence of unified cuts.

Inputs are separately retained exact scorer/custody wires, not learned from the
journal being checked. This verifies accounting, not real semantic equivalence.
"""
from collections import defaultdict
from datetime import datetime
import json
import re
from journal_reconcile import need, integer, hash_text, exact_json, unique_units, is_digest, ReconciliationError, BANDS
from unified_reconcile import exact_bundle


# Frozen E02 and mathematical evaluators hash JSON.stringify in insertion order.
# The expansion and marginal writers instead use lexicographically sorted keys.
# Authenticate *both* retained and exported bytes before selecting a parser; never
# normalize historic bytes or use the untrusted payload itself to choose a route.
INCUMBENT_RULES = {
    'e02:checking-efficiency': ('lts-contribution-scoring-automated', 'E02-matched-cpu-v1', 'e02:'),
    'mathematical:verified-impact': ('lts-mathematical-valuation', 'mathematical-verified-units-v1', 'mathematical:'),
}
INCUMBENT_FIELDS = {'policyId','policyRevision','policyDigest','evidenceDigest','ruleId','workId',
                    'purposeId','band','amountMinor','allocations'}


def retained_valuation(exported_wire, retained_wire, valuation_digest, purpose):
    """Decode the known writer format only after exact custody and digest checks."""
    need(isinstance(retained_wire,str) and len(retained_wire)<=65536 and
         exported_wire==retained_wire and is_digest(valuation_digest), 'changed exact valuation bytes')
    try:
        need(len(retained_wire.encode('utf-8'))<=65536 and hash_text(retained_wire)==valuation_digest,
             'changed exact valuation digest')
    except UnicodeError as exc:
        raise ReconciliationError('invalid valuation encoding') from exc
    if purpose not in INCUMBENT_RULES:
        need(purpose in ('expanded-recognition-shadow','e01:marginal-shortening-shadow'), 'unrecognized retained valuation route')
        return exact_json(retained_wire)

    def unique_fields(items):
        need(len(items)==len(dict(items)), 'duplicate incumbent wire field')
        return dict(items)

    def invalid_number(_):
        raise ReconciliationError('invalid incumbent wire number')

    try:
        v=json.loads(retained_wire,object_pairs_hook=unique_fields,
                     parse_float=invalid_number,parse_constant=invalid_number)
        # JSON.stringify preserves object insertion order. Require the exact compact
        # representation without imposing sorted keys on the frozen writer.
        need(json.dumps(v,ensure_ascii=False,separators=(',',':'),allow_nan=False)==retained_wire,
             'invalid compact incumbent wire')
    except (ValueError,TypeError,RecursionError) as exc:
        raise ReconciliationError('invalid incumbent valuation wire') from exc
    need(isinstance(v,dict) and set(v)==INCUMBENT_FIELDS, 'invalid incumbent valuation shape')
    policy,rule,prefix=INCUMBENT_RULES[purpose]
    need((v['policyId'],v['ruleId'],v['purposeId'])==(policy,rule,purpose)
         and isinstance(v['policyRevision'],str) and re.fullmatch(r'[a-z0-9][a-z0-9.-]{0,100}',v['policyRevision'])
         and isinstance(v['workId'],str) and v['workId'].startswith(prefix) and is_digest(v['workId'][len(prefix):])
         and is_digest(v['policyDigest']) and is_digest(v['evidenceDigest']), 'invalid incumbent valuation binding')
    amount=integer(v['amountMinor'],1)
    band=v['band']
    need(isinstance(band,str) and ((band in BANDS and amount==BANDS[band]) or
         (purpose=='mathematical:verified-impact' and band=='exceptional' and amount>BANDS['major'])),
         'invalid incumbent band or amount')
    shares=v['allocations'];need(isinstance(shares,list) and 1<=len(shares)<=50, 'invalid incumbent allocations')
    ids=[]
    for share in shares:
        need(isinstance(share,dict) and set(share)=={'beneficiaryId','entitlementId','minor'}, 'invalid incumbent share shape')
        actor=share['beneficiaryId']
        need(isinstance(actor,str) and re.fullmatch(r'github:[1-9][0-9]{0,19}',actor)
             and int(actor[7:])<=18446744073709551615, 'invalid incumbent beneficiary')
        entitlement=hash_text(json.dumps([v['workId'],purpose,actor],separators=(',',':')))
        need(share['entitlementId']==entitlement, 'invalid incumbent entitlement')
        integer(share['minor'],1);ids.append(actor)
    need(ids==sorted(set(ids)), 'duplicate or unordered incumbent beneficiaries')
    return v


def verify_rotating(cuts, expected, exported):
    """cuts: ordered exact bundles; expected[digest]: payload, accountingDigest, predecessor.
    exported: actual movement/outbox/origin/unit/activity/totals rows plus rotation_links.
    Every selected entry must have one recorded movement in this completed replay.
    """
    order = [c['digest'] for c in cuts]
    need(bool(order) and len(order) == len(set(order)), 'invalid rotation chain')
    index = {x:i for i,x in enumerate(order)}
    entries = {}
    for bundle in cuts:
        doc = exact_bundle(bundle, 'lts.recognition.unified-cut.v1')
        for entry in doc['entries']:
            vd = entry['valuationDigest']
            need(vd not in entries, 'candidate replayed in another cut')
            entries[vd] = (bundle['digest'], entry)
    need(set(entries) == set(expected), 'retained candidate census differs')
    movements = exported['movements']; outbox = {o['movement_digest']:o for o in exported['outbox']}
    need(len(movements)==len(entries)==len(outbox)==len(exported['outbox']), 'movement/outbox census differs')
    heads, origins, units, activity, balances = {}, {}, {}, {}, defaultdict(int)
    seen, auth_ids, cut_positions = set(), set(), defaultdict(list)
    last_seq, last_index = 0, -1
    for row in sorted(movements,key=lambda r:r['sequence']):
        vd = row['valuation_digest']; need(vd in entries and vd not in seen,'unexpected or duplicate movement')
        seen.add(vd); cut,e = entries[vd]; seq=integer(row['sequence'],1)
        need(seq>last_seq and index[cut]>=last_index,'movement crosses retired cut');last_seq,last_index=seq,index[cut]
        want=expected[vd];raw=want['payload'];val=retained_valuation(row['payload'],raw,vd,e['purposeId']);a=row['authorization'];parent=row['previous_movement_digest']
        need(parent==want.get('predecessor')==row['scorer_previous']==a['previous_movement_digest'],'changed exact valuation or predecessor')
        need(a['id'] not in auth_ids and a['valuation_digest']==vd and a['evidence_digest']==e['accountingDigest']==want['accountingDigest'] and a['coverage']=='complete' and a['overlap']=='clear','changed authorization')
        auth_ids.add(a['id']); md=hash_text(json.dumps(['automated-shadow-v1',a['id'],vd,parent]));ob=outbox.get(md)
        need(row['digest']==md and ob is not None and ob['movement_sequence']==seq and ob['projected_at'] is not None and datetime.fromisoformat(ob['recorded_at'].replace('Z','+00:00'))<datetime.fromisoformat(a['expires_at'].replace('Z','+00:00')),'movement/outbox/expiry mismatch')
        work=e['workId'];effect=e['effectDigest'];us=unique_units(e['units'])
        need((work,e['purposeId'],e['policyDigest'])==(val['workId'],val['purposeId'],val['policyDigest']) and (row['work_id'],row['purpose_id'])==(work,e['purposeId']),'changed work or policy')
        if 'achievementDigest' in val: need(val['achievementDigest']==effect and set(val['newUnits'])==us,'changed canonical effect')
        if parent is None:
            need(work not in heads and effect not in origins and not us.intersection(units),'prior global compensation overlap')
            origins[effect]={'achievement_digest':effect,'work_id':work,'valuation_digest':vd,'movement_digest':md}
            for u in us:units[u]=effect
            old={}
        else:
            need(work in heads and heads[work][0]==parent and effect in origins and origins[effect]['work_id']==work,'correction does not bind latest original')
            old_val=heads[work][1];old_entry=heads[work][2]
            core=lambda x:{k:v for k,v in x.items() if k not in ('allocations','evidenceDigest')}
            ident=lambda x:{k:v for k,v in x['selection'].items() if k not in ('admissionDigests','verificationDigests','verificationTimes')}
            need(core(old_val)==core(val) and old_val['evidenceDigest']!=val['evidenceDigest'] and old_val['allocations']!=val['allocations'] and ident(old_entry)==ident(e) and set(old_entry['units'])==us,'correction changed original value or priority')
            old={s['beneficiaryId']:s['minor'] for s in old_val['allocations']}
        shares=val['allocations'];ids=[s['beneficiaryId'] for s in shares];amount=integer(val['amountMinor'],1)
        need(bool(ids) and ids==sorted(set(ids)), 'invalid beneficiaries')
        q,rem=divmod(amount,len(ids));now={}
        for i,s in enumerate(shares):
            n=integer(s['minor'],1);need(n==q+(i<rem),'incorrect share');now[s['beneficiaryId']]=n
        for actor in set(old)|set(now):
            delta=now.get(actor,0)-old.get(actor,0)
            if delta:activity[(seq,actor)]=delta;balances[actor]+=delta
        heads[work]=(md,val,e);cut_positions[cut].append((seq,md))
    links=exported['rotation_links'];need(len(links)==len(order)-1,'rotation link census differs')
    by_parent={r['parent_cut']:r for r in links};need(len(by_parent)==len(links),'duplicate rotation parent')
    prior_movements=[]
    for i,cut in enumerate(order[:-1]):
        prior_movements.extend(cut_positions[cut]);r=by_parent.get(cut)
        need(r is not None and r['successor_cut']==order[i+1] and r['expansion_successor']==exact_bundle(cuts[i+1],'lts.recognition.unified-cut.v1')['expansionCutDigest'] and r['opening_count']==len(prior_movements) and r['opening_tail']==(prior_movements[-1][1] if prior_movements else None) and is_digest(r['opening_digest']),'rotation opening or successor differs')
    need(exported['active_cut']==order[-1],'active cut differs')
    need(seen==set(entries),'unposted selected candidate')
    need({r['achievement_digest']:r for r in exported['origins']}==origins and len(exported['origins'])==len(origins),'origin census differs')
    need({r['unit_digest']:r['achievement_digest'] for r in exported['units']}==units and len(exported['units'])==len(units),'unit census differs')
    need({(a['movement_sequence'],a['beneficiary_id']):a['delta_minor'] for a in exported['activity']}==activity and len(exported['activity'])==len(activity),'projected activity differs')
    actual={r['beneficiary_id']:r['amount_minor'] for r in exported['totals']};balance={k:v for k,v in balances.items() if v}
    need(len(actual)==len(exported['totals']) and {k:v for k,v in actual.items() if v}==balance and all(v>=0 for v in balances.values()),'projected balance differs')
    need(sum(balance.values())==sum(val['amountMinor'] for _,val,_ in heads.values()),'closing conservation differs')
    return {'cuts':len(order),'movements':len(seen),'origins':len(origins),'totalMinor':sum(balance.values()),'balances':dict(sorted(balance.items())),'earned':False}
