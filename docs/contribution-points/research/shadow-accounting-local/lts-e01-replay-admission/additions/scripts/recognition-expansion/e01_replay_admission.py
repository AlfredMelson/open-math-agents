"""Independent exact-scope E01 replay admission oracle, NOT a writer.

The original bundle and private snapshot must already have been independently
reconciled against the journal. Signatures are authenticated by the external
Node fixture using pinned keys, not by this arithmetic/lineage oracle.
"""
from collections import defaultdict
from journal_reconcile import canonical, digest, fact, hash_text, integer, is_digest, need, exact_json
from unified_reconcile import marginal, curve
from all_family_correction_preflight import actor, entitlement

PURPOSE='e01:marginal-shortening-shadow'
MAX=9007199254740991
SCHEMA='lts.e01.replay-admission.v1'
HEAD_KIND='e01-replay-scope-head'
REVIEW_KIND='e01-replay-invalidation-review'
MODE='synthetic-shadow-only'


def shape(value, keys, reason):
    need(type(value) is dict and set(value)==set(keys.split()), reason)


def shares(work, amount, owners):
    need(isinstance(owners,list) and 1<=len(owners)<=50 and all(actor(a) for a in owners) and owners==sorted(set(owners)), 'invalid current ownership census')
    integer(amount,0)
    if amount==0:return []
    need(amount>=len(owners),'positive share granularity unresolved')
    q,r=divmod(amount,len(owners))
    return [{'beneficiaryId':a,'entitlementId':entitlement(work,PURPOSE,a),'minor':q+(i<r)} for i,a in enumerate(owners)]


def context(bundle,snapshot):
    marginal(bundle)
    doc=exact_json(bundle['wire']); f=doc['frontier']['body']; rows=doc['rows']; scope=f['scopeDigest']
    need(1<=len(rows)<=128,'incomplete marginal history')
    need(type(snapshot) is dict and snapshot.get('schema')=='lts.recognition.ownership-read-rehearsal.v1' and snapshot.get('earned') is False and snapshot.get('publicationAuthorized') is False and all(is_digest(snapshot.get(k)) for k in ('activeCut','journalDigest')),'unqualified private snapshot')
    records=snapshot['records'];need(type(records) is list and 1<=len(records)<=256,'invalid private record census')
    by={r['workId']:r for r in records};need(len(by)==len(records),'duplicate current record')
    all_effects={r['effectDigest'] for r in records};need(len(all_effects)==len(records),'duplicate effect census')
    b=defaultdict(int);heads=set();valuations=set()
    for r in records:
        h=r['history'];c=r['current'];need(r.get('earned') is False and type(h) is list and 1<=len(h)<=2 and h[-1]['valuation']==c and h[0]['previousMovementDigest'] is None,'unbound private history')
        need(len(h)==1 and r['status']=='recognized' or len(h)==2 and r['status']=='corrected' and h[1]['previousMovementDigest']==h[0]['movementDigest'],'invalid private history chain')
        for v in h:
            md,vd=v['movementDigest'],v['valuation']['resultDigest'];need(is_digest(md) and is_digest(vd) and md not in heads and vd not in valuations,'duplicate or invalid movement identity');heads.add(md);valuations.add(vd)
        owners=[s['beneficiaryId'] for s in c['allocations']];need(owners==sorted(set(owners)) and all(actor(a) for a in owners) and len(owners)>0,'invalid current owner order')
        need(sum(integer(s['minor'],1) for s in c['allocations'])==integer(c['amountMinor'],1),'current allocation conservation differs')
        for s in c['allocations']:b[s['beneficiaryId']]+=s['minor']
    need(dict(b)==snapshot['balances'] and sum(b.values())==integer(snapshot['totalMinor'],1),'private balances differ')
    original_marginal={r['valuation']['workId'] for r in rows if r['valuation'] is not None}
    need({r['workId'] for r in records if r['purposeId']==PURPOSE}==original_marginal,'incomplete live marginal census')
    return doc,by


def head_body(bundle,snapshot):
    doc,_=context(bundle,snapshot)
    return {'mode':MODE,'activeCut':snapshot['activeCut'],'journalDigest':snapshot['journalDigest'],'snapshotDigest':digest(snapshot),'marginalCutDigest':bundle['digest'],'scopeDigest':doc['frontier']['body']['scopeDigest'],'complete':True,'earned':False}


def invalidation(bundle,effect,witness):
    doc=exact_json(bundle['wire']); matches=[r for r in doc['rows'] if r['effectDigest']==effect]
    need(len(matches)==1 and is_digest(witness),'unknown invalidation or witness')
    r=matches[0]
    return {'effectDigest':effect,'selectionDigest':r['selectionDigest'],'measurementDigest':fact(r['measurement'],'e01-verified-comparison'),'witnessDigest':witness}


def review_body(custody,bundle,exclusions):
    need(type(exclusions) is list and 1<=len(exclusions)<=128,'invalid exclusion census')
    doc=exact_json(bundle['wire']);effects={r['effectDigest'] for r in doc['rows']}
    selected=[r['effectDigest'] for r in exclusions]
    need(all(is_digest(e) for e in selected) and selected==sorted(set(selected)) and set(selected)<=effects,'unknown, duplicate or unordered invalidations')
    for r in exclusions:
        need(r==invalidation(bundle,r['effectDigest'],r['witnessDigest']),'invalidation does not bind exact retained comparison')
    return {'mode':MODE,'custodyDigest':fact(custody,HEAD_KIND),'disposition':'exclude-candidates-replay-entire-scope','invalidations':exclusions,'complete':True,'retainedMeasurementsValid':True,'openingFrontierUnchanged':True,'earned':False}


def derive(bundle,snapshot,custody,review):
    doc,by=context(bundle,snapshot); p=doc['policy']['body']; f=doc['frontier']['body']; scope=f['scopeDigest']; anchor=f['anchorChars']; initial=f['bestPriorChars']; original=doc['rows']
    cd=fact(custody,HEAD_KIND); rd=fact(review,REVIEW_KIND)
    need(custody['body']==head_body(bundle,snapshot),'scope custody differs from exact current snapshot')
    need(custody['issuer']!=review['issuer'] and all(x['issuer'] not in {custody['issuer'],review['issuer']} for x in [doc['policy'],doc['frontier']]+[r[k] for r in original for k in ('measurement','ownership')]),'aliased replay custody')
    excluded=review['body']['invalidations'];need(review['body']==review_body(custody,bundle,excluded),'review does not bind exact complete scope')
    excluded={r['effectDigest'] for r in excluded}
    rows=[];best=initial;opening=curve(p,anchor,best);current=opening
    for ordinal,r in enumerate(original,1):
        effect=r['effectDigest'];work='e01m:'+digest(['lts.e01.marginal-work.v1',scope,effect]);before=integer(r['marginalMinor']);old=[r['previousBestChars'],r['bestChars']]
        v=r['valuation'];rec=by.get(work);original_md=head_md=head_vd=before_unit=None
        if before:
            need(rec is not None and (rec['purposeId'],rec['effectDigest'],rec['sourceDigest'],rec['targetId'])==(PURPOSE,effect,r['sourceDigest'],f['targetId']),'marginal original record binding differs')
            h=rec['history'];c=rec['current'];prior=h[0]['valuation'];need(prior['resultDigest']==r['valuationDigest'] and prior['amountMinor']==c['amountMinor']==before and prior['policyDigest']==c['policyDigest']==v['policyDigest'] and prior['ruleId']==c['ruleId']==v['ruleId'] and prior['allocations']==[{k:s[k] for k in ('beneficiaryId','minor')} for s in v['allocations']],'original or current marginal amount differs')
            original_md=h[0]['movementDigest'];head_md=h[-1]['movementDigest'];head_vd=c['resultDigest'];owners=[s['beneficiaryId'] for s in c['allocations']];before_shares=shares(work,before,owners)
            need(c['allocations']==[{k:s[k] for k in ('beneficiaryId','minor')} for s in before_shares],'current marginal shares differ')
            before_unit=digest(['lts.e01.marginal-length-interval.v1',scope,*old]);need(v['newUnits']==[before_unit],'original permanent interval differs')
        else:
            need(rec is None and not any(x['effectDigest']==effect for x in snapshot['records']),'zero candidate already has an award or alias');owners=r['ownership']['body']['beneficiaries'];before_shares=[]
        prior_best=best
        if effect not in excluded:best=min(best,r['measurement']['body']['normalizedChars'])
        next_value=curve(p,anchor,best);after=integer(next_value-current);current=next_value;new=[prior_best,best]
        after_shares=shares(work,after,owners);after_unit=digest(['lts.e01.marginal-length-interval.v1',scope,*new]) if after else None
        supersedes=[]
        if after:
            for previous in original:
                if previous['marginalMinor']<=0:continue
                high=min(prior_best,previous['previousBestChars']);low=max(best,previous['bestChars'])
                if high>low:supersedes.append({'effectDigest':previous['effectDigest'],'unitDigest':previous['valuation']['newUnits'][0],'overlap':[high,low]})
        old_amounts={s['beneficiaryId']:s['minor'] for s in before_shares};new_amounts={s['beneficiaryId']:s['minor'] for s in after_shares}
        ds=[{'beneficiaryId':a,'entitlementId':entitlement(work,PURPOSE,a),'minorDelta':new_amounts.get(a,0)-old_amounts.get(a,0)} for a in sorted(old_amounts.keys()|new_amounts.keys()) if new_amounts.get(a,0)!=old_amounts.get(a,0)]
        need(sum(d['minorDelta'] for d in ds)==after-before,'row delta conservation differs')
        action='reverse' if before and not after else 'open' if after and not before else 'revise' if before and after and (before!=after or old!=new) else 'retain' if before else 'zero'
        rows.append({'ordinal':ordinal,'effectDigest':effect,'workId':work,'sourceDigest':r['sourceDigest'],'selectionDigest':r['selectionDigest'],'measurementDigest':fact(r['measurement'],'e01-verified-comparison'),'excluded':effect in excluded,'beforeMinor':before,'afterMinor':after,'beforeInterval':old,'afterInterval':new,'beforeUnit':before_unit,'afterUnit':after_unit,'originalMovement':original_md,'headMovement':head_md,'headValuation':head_vd,'owners':owners,'beforeAllocations':before_shares,'afterAllocations':after_shares,'deltas':ds,'overlappingOriginalReservations':supersedes,'action':action})
    old_total=sum(r['beforeMinor'] for r in rows);new_total=sum(r['afterMinor'] for r in rows)
    need(old_total==doc['totalMarginalMinor'] and new_total==current-opening and new_total<=old_total,'scope conservation differs')
    for key in ('before','after'):
        cursor=initial;seen=set()
        for row in rows:
            hi,lo=row[key+'Interval'];need(hi==cursor and 0<lo<=hi,'noncontiguous low-water scope');cursor=lo
            unit=row[key+'Unit'];need(unit is None or hi>lo and unit not in seen,'duplicate or empty interval reservation')
            if unit is not None:seen.add(unit)
        need(cursor==(original[-1]['bestChars'] if key=='before' else best),'low-water scope tail differs')
    # Full closing-head census plus independent application of deltas.
    closing=defaultdict(int)
    for rec in snapshot['records']:
        if rec['purposeId']!=PURPOSE:
            for s in rec['current']['allocations']:closing[s['beneficiaryId']]+=s['minor']
    for row in rows:
        for s in row['afterAllocations']:closing[s['beneficiaryId']]+=s['minor']
    projected=dict(snapshot['balances'])
    for row in rows:
        for delta in row['deltas']:
            a=delta['beneficiaryId'];projected[a]=projected.get(a,0)+delta['minorDelta']
    need(all(type(v) is int and 0<=v<=MAX for v in projected.values()) and dict(closing)=={a:v for a,v in projected.items() if v},'prospective balances differ')
    global_after=integer(sum(closing.values()),0);need(global_after==snapshot['totalMinor']-old_total+new_total,'global conservation differs')
    return {'schema':'lts.e01.replay-plan.v1','mode':MODE,'activeCut':snapshot['activeCut'],'journalDigest':snapshot['journalDigest'],'snapshotDigest':digest(snapshot),'marginalCutDigest':bundle['digest'],'scopeDigest':scope,'policyDigest':fact(doc['policy'],'e01-marginal-policy'),'custodyDigest':cd,'reviewDigest':rd,'openingBestChars':initial,'originalBestChars':original[-1]['bestChars'],'proposedBestChars':best,'rows':rows,'originalMinor':old_total,'proposedMinor':new_total,'globalBeforeMinor':snapshot['totalMinor'],'globalAfterMinor':global_after,'proposedBalances':dict(closing),'newlyPositive':sum(r['action']=='open' for r in rows),'reversed':sum(r['action']=='reverse' for r in rows),'revised':sum(r['action']=='revise' for r in rows),'earned':False,'postingAuthorized':False}


def packet(bundle,snapshot,custody,review):
    plan=derive(bundle,snapshot,custody,review)
    return {'schema':SCHEMA,'mode':MODE,'custody':custody,'review':review,'plan':plan,'planDigest':digest(plan),'earned':False,'postingAuthorized':False}


def verify_packet(bundle,snapshot,candidate):
    expected=packet(bundle,snapshot,candidate['custody'],candidate['review'])
    need(canonical(candidate)==canonical(expected),'exact replay plan differs from independent computation')
    return expected


def check_global_units(plan, export):
    """Independent exact-digest cross-family reservation check on the real export.

    This is not a semantic overlap proof for arbitrary other-family effects.
    Old reservations remain intact; exact reuse needs an explicit supersession.
    """
    orig={r['unit_digest']:r['achievement_digest'] for r in export['units']}
    need(len(orig)==len(export['units']),'duplicate original unit reservation')
    entries={(r['cut_digest'],r['valuation_digest']):r['entry']['effectDigest'] for r in export['reserved_entries']}
    need(len(entries)==len(export['reserved_entries']),'duplicate reserved entry')
    reserved=defaultdict(set)
    for r in export['reserved_units']:
        k=(r['cut_digest'],r['valuation_digest']);need(k in entries,'orphan reserved unit');reserved[r['unit_digest']].add(entries[k])
    for row in plan['rows']:
        u=row['beforeUnit'];n=row['afterUnit'];e=row['effectDigest']
        if u is not None:need(orig.get(u)==e and reserved[u]=={e},'missing or changed original interval reservation')
        if n is not None:
            allowed={r['effectDigest'] for r in row['overlappingOriginalReservations'] if r['unitDigest']==n}
            need((n not in orig or orig[n] in allowed) and reserved[n]<=allowed,'proposed interval conflicts with a different reserved effect')
    return True
