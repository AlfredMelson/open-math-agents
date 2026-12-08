"""Independent, bounded full-census certificate replay for a settled ownership cut.

This does not replace the independently qualified 056/057 custody audit. It
compares the real publication export against that audit's immutable journal
export and recomputes all beneficiary movements, membership, and 034 receipt.
"""
from collections import defaultdict
from datetime import datetime
import hashlib,json

def require(ok, reason):
    if not ok: raise ValueError(reason)

def sha(s): return hashlib.sha256(s.encode('utf-8')).hexdigest()
def line_digest(lines): return sha(''.join(f'{line}\n' for line in lines))
def policy_set_digest(anchor, approved):
    return sha('\n'.join(['lts-publication-policy-set-v1',anchor,*sorted(approved)]))

def independent_journal(audited):
    moves=sorted(audited['movements'],key=lambda x:x['sequence']);outbox={o['movement_sequence']:o for o in audited['outbox']}
    require(len(moves)==len(outbox)==len(audited['outbox']) and 1<=len(moves)<=4096,'incomplete journal/outbox census')
    heads={};activity={};balances=defaultdict(int);seen=set();prior=0
    for m in moves:
        seq=m['sequence'];md=m['digest'];auth=m['authorization'];payload=m['payload'];v=json.loads(payload)
        require(type(seq) is int and seq>prior and md not in seen,'duplicate or unordered movements');prior=seq;seen.add(md)
        require(sha(payload)==m['valuation_digest'] and auth['valuation_digest']==m['valuation_digest'] and auth['id']==m['authorization_id'],'valuation or authorization binding differs')
        require((v['workId'],v['purposeId'])==(m['work_id'],m['purpose_id']) and auth['coverage']=='complete' and auth['overlap']=='clear','journal scope or clearance differs')
        key=(m['work_id'],m['purpose_id']);old=heads.get(key);parent=old[0] if old else None
        require(parent==m['previous_movement_digest']==m['scorer_previous']==auth['previous_movement_digest'],'journal predecessor differs')
        require(sha(json.dumps(['automated-shadow-v1',auth['id'],m['valuation_digest'],parent]))==md,'movement digest differs')
        require(seq in outbox and outbox[seq]['movement_digest']==md and outbox[seq]['projected_at'] is not None,'missing projected membership')
        require(datetime.fromisoformat(auth['expires_at'])>datetime.fromisoformat(outbox[seq]['recorded_at']),'expired movement authority')
        rows=v['allocations'];ids=[r['beneficiaryId'] for r in rows];total=v['amountMinor'];n=len(rows)
        require(1<=n<=20 and ids==sorted(set(ids)) and type(total) is int and 0<total<=2**53-1,'invalid allocation census')
        shares={a['beneficiaryId']:a['minor'] for a in rows};q,r=divmod(total,n)
        require(q>0 and all(type(a['minor']) is int and a['minor']==q+(i<r) for i,a in enumerate(rows)),'invalid allocation shares')
        if old:
            require(total==sum(old[1].values()) and old[1]!=shares,'not an ownership-only correction')
        for actor in set(shares)|set(old[1] if old else {}):
            delta=shares.get(actor,0)-(old[1].get(actor,0) if old else 0)
            if delta: activity[seq,actor]=delta;balances[actor]+=delta
        heads[key]=(md,shares)
    observed={(a['movement_sequence'],a['beneficiary_id']):a['delta_minor'] for a in audited['activity']}
    require(len(observed)==len(audited['activity']) and observed==activity,'audited activity differs')
    closing={a:n for a,n in balances.items() if n};observed_totals={a['beneficiary_id']:a['amount_minor'] for a in audited['totals'] if a['amount_minor']}
    require(all(n>0 for n in closing.values()) and closing==observed_totals and all(a['amount_minor']>=0 for a in audited['totals']),'audited balances differ')
    return moves,activity,closing,heads

def verify_cut(cut, source, activity_rows, audited, plan, epoch, through):
    moves,activity,balances,heads=independent_journal(audited)
    approved={r['valuation']['policyDigest'] for r in plan['records']}
    require(2<=len(approved)<=16 and plan['policy'] in approved,'invalid publication policy set')
    members=line_digest(f"{m['sequence']}:{m['digest']}" for m in moves)
    require((cut['epoch'],cut['scope_digest'],cut['policy_digest'],cut['policy_set_digest'])==(epoch,plan['scope'],plan['policy'],policy_set_digest(plan['policy'],approved)),'cut scope or sealed policy set differs')
    require((cut['base_generation'],cut['base_revision'],cut['through_revision'],cut['new_count'],cut['member_count'],cut['delta_digest'],cut['member_digest'])==(None,0,through,len(moves),len(moves),members,members),'cut membership differs')
    require(type(cut['generation']) is int and cut['generation']>0 and isinstance(cut['captured_at'],str),'invalid generation or capture')
    require(len(source)==len(moves),'publication source census differs')
    for observed,m in zip(source,moves):
        expected={'sequence':m['sequence'],'movement_digest':m['digest'],'work_id':m['work_id'],'purpose_id':m['purpose_id'],'previous_movement_digest':m['previous_movement_digest'],'valuation_digest':m['valuation_digest'],'payload':m['payload'],'scorer_previous':m['scorer_previous'],'authorization':m['authorization'],'expiry_passed_at_recording':False,'member_of_delta':True}
        require(all(k in observed and observed[k]==v for k,v in expected.items()),'publication source differs from audited bytes')
        require(json.loads(m['payload'])['policyDigest'] in approved,'unsealed publication movement policy')
    actual={(a['movement_sequence'],a['beneficiary_id']):a['delta_minor'] for a in activity_rows}
    require(len(actual)==len(activity_rows) and actual==activity,'publication activity differs')
    require(len(plan['records'])==len(heads) and sum(balances.values())==plan['totalMinor'],'published record census or total differs')
    by_work={m['work_id']:m for m in moves}
    seen=set()
    for r in plan['records']:
        w=r['id'];require(w not in seen and w in by_work,'duplicate or missing staged work');seen.add(w)
        m=by_work[w];v=json.loads(m['payload']);rv=r['valuation'];require(r['earned'] is False and rv['resultDigest']==m['valuation_digest'] and all(rv[k]==v[k] for k in ('amountMinor','band','ruleId','policyDigest','policyRevision','evidenceDigest')) and rv['allocations']==[{'contributorId':a['beneficiaryId'],'amountMinor':a['minor']} for a in v['allocations']],'staged head differs from audited journal')
    digest=line_digest(f'{seq}:{actor}:{delta}' for (seq,actor),delta in sorted(activity.items()))
    receipt=sha(json.dumps(['lts-recognition-delta-receipt-v1',cut,digest],sort_keys=True,separators=(',',':'),ensure_ascii=True))
    return {'receipt':receipt,'activityDigest':digest,'memberDigest':members,'movements':len(moves),'totalMinor':sum(balances.values()),'balances':balances,'earned':False}
