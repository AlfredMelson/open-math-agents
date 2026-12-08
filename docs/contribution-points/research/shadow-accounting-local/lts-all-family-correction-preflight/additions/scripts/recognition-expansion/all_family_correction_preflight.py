"""Independent, nonposting accounting oracle for a FIRST ownership correction.

Inputs are separately retained, fully settled synthetic opening originals.
The existing overlap/settlement verifier must establish the opening cut first.
The Node preparer authenticates fixture attestations; this oracle independently
recomputes exact wire bytes and arithmetic, not signature validity or real ownership.
No database writes, authority, posting or economic correction instructions.
"""
from collections import defaultdict
import json, re
from journal_reconcile import canonical, digest, hash_text, is_digest, integer, need, fact, unique_units, exact_json
from rotating_reconcile import retained_valuation
from unified_reconcile import marginal, curve
from settlement_continuity import FAMILIES, unique_by

MAX64=2**63-1
MARGINAL=FAMILIES[3]
MODERN={FAMILIES[0],MARGINAL}

def actor(a):
    return isinstance(a,str) and re.fullmatch(r'github:[1-9][0-9]{0,19}',a) is not None and int(a[7:])<=2**64-1

def compact(v,p):
    return canonical(v) if p in MODERN else json.dumps(v,ensure_ascii=False,separators=(',',':'),allow_nan=False)

def entitlement(work,p,a):
    return digest(['lts.expansion.entitlement.v1',work,a]) if p in MODERN else hash_text(compact([work,p,a],p))

def allocations(v,owners):
    n=integer(v['amountMinor'],1)
    need(isinstance(owners,list) and 1<=len(owners)<=min(n,50) and all(actor(a) for a in owners) and owners==sorted(set(owners)),'invalid independent ownership census')
    q,r=divmod(n,len(owners))
    return [{'beneficiaryId':a,'entitlementId':entitlement(v['workId'],v['purposeId'],a),'minor':q+(i<r)} for i,a in enumerate(owners)]

def opening_items(entries,expected,ex):
    """Bind every original to the separately supplied entry and actual opening head.
    Require a complete settled *original-only* census, not an arbitrary journal.
    The prior independently qualified overlap replay verifies cuts and chronology.
    """
    entries=unique_by(entries,lambda e:e['valuationDigest'],'duplicate retained original')
    moves=unique_by(ex['movements'],lambda m:m['valuation_digest'],'duplicate opening movement')
    reservations=unique_by(ex['reserved_entries'],lambda r:r['valuation_digest'],'duplicate reservation')
    orig=unique_by(ex['origins'],lambda r:r['achievement_digest'],'duplicate origin')
    units=unique_by(ex['units'],lambda r:r['unit_digest'],'duplicate unit')
    bound=unique_by(ex['bound_authorizations'],lambda r:r['valuation_digest'],'duplicate authorization')
    reserved_units=unique_by(ex['reserved_units'],lambda r:r['unit_digest'],'duplicate reserved unit')
    need(is_digest(ex['active_cut']) and set(entries)==set(expected)==set(moves)==set(reservations)==set(bound),'incomplete settled opening cut')
    need(len({e['workId'] for e in entries.values()})==len(entries)==len({e['effectDigest'] for e in entries.values()}),'duplicate canonical work or effect')
    need(set(orig)=={e['effectDigest'] for e in entries.values()},'opening origin census differs')
    need(set(units)==set(reserved_units)=={u for e in entries.values() for u in e['units']} and len(units)==sum(len(e['units']) for e in entries.values()),'opening unit census differs')
    items={};balances=defaultdict(int);history=defaultdict(int);activity={}
    for vd,e in entries.items():
        m=moves[vd];r=reservations[vd];b=bound[vd];a=m['authorization'];p=e['purposeId'];cut=r['cut_digest'];w=e['workId'];effect=e['effectDigest'];us=e['units'];seq=integer(m['sequence'],1)
        need(p in FAMILIES and r['entry']==e and r['valuation_digest']==vd and is_digest(cut) and is_digest(e['sourceDigest']) and is_digest(e['policyDigest']) and unique_units(us),'invalid exact reservation')
        need(b['cut_digest']==cut and b['authorization_id']==a['id'] and a['valuation_digest']==vd and a['evidence_digest']==e['accountingDigest']==expected[vd]['accountingDigest'] and a['coverage']=='complete' and a['overlap']=='clear','opening authorization differs')
        need(m['previous_movement_digest'] is m['scorer_previous'] is a['previous_movement_digest'] is None and (m['work_id'],m['purpose_id'])==(w,p),'not an original head')
        md=hash_text(json.dumps(['automated-shadow-v1',a['id'],vd,None]));need(md==m['digest'],'opening movement digest differs')
        v=retained_valuation(m['payload'],expected[vd]['payload'],vd,p)
        need((v['workId'],v['purposeId'],v['policyDigest'])==(w,p,e['policyDigest']) and (p not in MODERN or v['achievementDigest']==effect and v['newUnits']==us),'opening valuation changed scope')
        need(orig[effect]=={'achievement_digest':effect,'work_id':w,'valuation_digest':vd,'movement_digest':md},'opening origin differs')
        need(all(units[u]=={'unit_digest':u,'achievement_digest':effect} and reserved_units[u]=={'cut_digest':cut,'unit_digest':u,'valuation_digest':vd} for u in us),'opening unit ownership changed')
        need(v['allocations']==allocations(v,[a['beneficiaryId'] for a in v['allocations']]),'opening shares differ')
        for s in v['allocations']:
            act=s['beneficiaryId'];n=s['minor'];balances[act]+=n;history[act]+=n;key=(seq,act)
            need(key not in activity,'duplicate movement activity');activity[key]=n
        h={'schema':'lts.recognition.ownership-opening.v1','mode':'synthetic-shadow-only','workId':w,'purposeId':p,'effectDigest':effect,'policyDigest':e['policyDigest'],'sourceDigest':e['sourceDigest'],'sourceCutDigest':cut,'originalMovementDigest':md,'previousMovementDigest':md,'originalValuationDigest':vd,'previousValuationDigest':vd,'units':us,'complete':True,'earned':False}
        items[w]={'head':h,'originalWire':m['payload']}
    need(set(FAMILIES)=={item['head']['purposeId'] for item in items.values()},'missing recognition family')
    need(len({m['sequence'] for m in moves.values()})==len(moves) and len({m['digest'] for m in moves.values()})==len(moves) and len({m['authorization']['id'] for m in moves.values()})==len(moves),'duplicate opening movement identity')
    actual=unique_by(ex['activity'],lambda r:(r['movement_sequence'],r['beneficiary_id']),'duplicate projected activity')
    need({k:r['delta_minor'] for k,r in actual.items()}==activity,'opening activity differs')
    totals=unique_by(ex['totals'],lambda r:r['beneficiary_id'],'duplicate projected beneficiary')
    need({k:r['amount_minor'] for k,r in totals.items() if r['amount_minor']}==dict(balances) and all(type(r['amount_minor']) is int and r['amount_minor']>=0 for r in totals.values()),'opening balances differ')
    return {'items':items,'balances':dict(balances),'positiveHistory':dict(history),'totalMinor':sum(balances.values()),'reservationDigest':digest(sorted([digest(e) for e in entries.values()])), 'unitDigest':digest(sorted([digest(r) for r in reserved_units.values()])),'earned':False}

def verify_plan(item,owners,retained):
    """Check the exact signed fixture inputs and compare an independent plan.
    Receipt authentication was performed by the separate JS evaluator.
    No result from this routine is a writer authorization.
    """
    h=item['head'];p=h['purposeId'];raw=item['originalWire'];old=retained_valuation(raw,raw,h['originalValuationDigest'],p)
    need(h['originalMovementDigest']==h['previousMovementDigest'] and h['originalValuationDigest']==h['previousValuationDigest'] and h['complete'] is True and h['earned'] is False,'stale original head')
    c=retained['custody'];r=retained['review'];out=retained['result'];hd=digest(h);cd=fact(c,'all-family-ownership-head');rd=fact(r,'all-family-ownership-review')
    need(c['body']==h and c['issuer']!=r['issuer'],'changed custody or aliased role')
    need(r['body']=={'mode':'synthetic-shadow-only','headDigest':cd,'disposition':'correct-ownership-only','beneficiaries':owners,'witnessDigest':r['body']['witnessDigest'],'complete':True,'earned':False} and is_digest(r['body']['witnessDigest']),'changed exact ownership decision')
    new=allocations(old,owners);need(new!=old['allocations'],'no ownership change')
    after={**old,'evidenceDigest':digest(['lts.recognition.ownership-revision-evidence.v1',hd,cd,rd]),'allocations':new}
    a={r['beneficiaryId']:r['minor'] for r in old['allocations']};b={r['beneficiaryId']:r['minor'] for r in new}
    ds=[{'beneficiaryId':k,'entitlementId':entitlement(h['workId'],p,k),'minorDelta':b.get(k,0)-a.get(k,0)} for k in sorted(a.keys()|b.keys()) if b.get(k,0)!=a.get(k,0)]
    need(sum(d['minorDelta'] for d in ds)==0,'ownership correction does not conserve value')
    wire=compact(after,p)
    plan={'schema':'lts.recognition.ownership-correction-preflight.v1','mode':'synthetic-shadow-only','workId':h['workId'],'purposeId':p,'effectDigest':h['effectDigest'],'policyDigest':h['policyDigest'],'sourceCutDigest':h['sourceCutDigest'],'headDigest':hd,'custodyDigest':cd,'reviewDigest':rd,'originalMovementDigest':h['originalMovementDigest'],'previousMovementDigest':h['previousMovementDigest'],'originalValuationDigest':h['originalValuationDigest'],'reservedUnits':h['units'],'amountMinor':old['amountMinor'],'candidateWire':wire,'candidateDigest':hash_text(wire),'deltas':ds,'earned':False,'postingAuthorized':False}
    need(out=={'status':'prepared-nonposting-ownership-correction','plan':plan,'planDigest':digest(plan),'earned':False,'postingAuthorized':False},'independently recomputed correction differs')
    return plan

def simulate(opening, requests, retained):
    """Single batch, one first revision per work, replay deterministically.
    No mutations: every outstanding original reservation remains permanent.
    """
    need(len(requests)==len(retained) and 1<=len(requests)<=256,'incomplete correction census')
    balances=defaultdict(int,opening['balances']);history=defaultdict(int,opening['positiveHistory']);seen=set();plans=[];families=set();gross=0
    for req,out in zip(requests,retained):
        w=req['head']['workId'];item=opening['items'].get(w)
        need(item is not None and item=={k:req[k] for k in ('head','originalWire')} and w not in seen,'unknown, stale or competing original head')
        plan=verify_plan(item,req['beneficiaries'],out);seen.add(w);plans.append(plan);families.add(plan['purposeId']);gross+=plan['amountMinor']
        for d in plan['deltas']:
            a=d['beneficiaryId'];n=d['minorDelta'];balances[a]+=n;history[a]+=max(n,0)
            need(0<=balances[a]<=MAX64 and history[a]<=MAX64,'projected integer balance overflow or underflow')
    need(sum(balances.values())==opening['totalMinor'],'global conservation differs')
    return {'plans':plans,'correctedWorks':len(seen),'families':sorted(families),'unchangedWorks':len(opening['items'])-len(seen),'grossReattributedMinor':gross,'totalMinor':opening['totalMinor'],'balances':dict(sorted((k,v) for k,v in balances.items() if v)),'reservationDigest':opening['reservationDigest'],'unitDigest':opening['unitDigest'],'earned':False,'postingAuthorized':False}

def marginal_invalidation_sensitivity(bundle,excluded):
    """Counterfactual economics only: no invalidity has been established.
    Replay ALL historical measured candidates, including originally zero rows.
    New positive rows or altered intervals cannot be admitted as simple revisions.
    This is not a corrected reservation plan and not an award decision.
    """
    marginal(bundle)  # independently verify exact original retained arithmetic first
    doc=exact_json(bundle['wire']);p=doc['policy']['body'];f=doc['frontier']['body'];rows=doc['rows']
    effects={r['effectDigest'] for r in rows}
    need(isinstance(excluded,set) and excluded and excluded<=effects,'unresolved hypothetical invalidity scope')
    anchor,best=f['anchorChars'],f['bestPriorChars'];opening=curve(p,anchor,best);current=opening;results=[]
    for r in rows:
        effect=r['effectDigest'];before_best=best
        if effect not in excluded:best=min(best,r['measurement']['body']['normalizedChars'])
        next_value=curve(p,anchor,best);minor=next_value-current;current=next_value
        results.append({'effectDigest':effect,'excluded':effect in excluded,'beforeMinor':r['marginalMinor'],'afterMinor':minor,'oldInterval':[r['previousBestChars'],r['bestChars']],'newInterval':[before_best,best]})
    need(sum(r['afterMinor'] for r in results)==current-opening,'counterfactual conservation differs')
    return {'status':'HELD_REQUIRES_ATOMIC_E01_SCOPE_REPLAY','scopeDigest':f['scopeDigest'],'rows':results,'beforeMinor':doc['totalMarginalMinor'],'afterMinor':current-opening,'newlyPositive':sum(r['beforeMinor']==0 and r['afterMinor']>0 for r in results),'changedAwardRows':sum(r['beforeMinor']!=r['afterMinor'] for r in results),'changedIntervals':sum(r['oldInterval']!=r['newInterval'] for r in results),'earned':False,'postingAuthorized':False}
