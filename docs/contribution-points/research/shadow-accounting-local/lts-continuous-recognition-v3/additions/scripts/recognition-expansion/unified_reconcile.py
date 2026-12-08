"""Independent integer/lineage replay of synthetic unified shadow plans.
No database writes or signature minting. Retain the externally authenticated
source/census evidence separately; this does not prove mathematical truth.
"""
from collections import defaultdict
from datetime import datetime
import json
from journal_reconcile import need, integer, is_digest, unique_units, exact_json, digest, hash_text, canonical, fact

MAX=9007199254740991
MARGINAL='e01:marginal-shortening-shadow'

def exact_bundle(bundle,schema):
    doc=exact_json(bundle['wire'])
    need(hash_text(bundle['wire'])==bundle['digest'] and doc['schema']==schema and doc['mode']=='synthetic-shadow-only' and doc['earned'] is False,'unbound exact shadow bundle')
    return doc

def curve(policy,anchor,best):
    integer(anchor,1);integer(best,1,anchor)
    saved=anchor-best;exc=integer(policy['exceptionalFromBps'],500,9999)
    previous_chars,previous_bps=20,0
    thresholds=policy['thresholds'];need(len(thresholds)==4,'unapproved marginal band curve')
    for t,amount in zip(thresholds,[50,300,1000,2000]):
        need(integer(t['minimumChars'],20)>=previous_chars and integer(t['minimumBps'],500,9999)>previous_bps and t['cumulativeMinor']==amount,'invalid marginal threshold')
        previous_chars=t['minimumChars'];previous_bps=t['minimumBps']
    need(exc>previous_bps,'invalid exceptional boundary')
    if saved*10000>=anchor*exc:
        rate=integer(policy['exceptionalRateMinorPerChar'],1)
        return integer(2000+(saved-(anchor*exc+9999)//10000+1)*rate,1)
    return max([0]+[t['cumulativeMinor'] for t in thresholds if saved>=t['minimumChars'] and saved*10000>=anchor*t['minimumBps']])

def marginal(bundle):
    doc=exact_bundle(bundle,'lts.e01.marginal-journal-input.v1')
    p=doc['policy']['body'];f=doc['frontier']['body'];pd=fact(doc['policy'],'e01-marginal-policy');fd=fact(doc['frontier'],'e01-complete-low-water-frontier')
    need(p['mode']=='synthetic-shadow-only' and f['policyDigest']==pd and f['metricDigest']==p['metricDigest'] and f['completeHistory'] is True,'unbound shortening frontier')
    anchor,best=f['anchorChars'],f['bestPriorChars'];opening=curve(p,anchor,best);last=f['through'];current=opening
    effects=set();artifacts={f['anchorArtifactDigest']:anchor}
    need(f['bestPriorArtifactDigest'] not in artifacts or artifacts[f['bestPriorArtifactDigest']]==best,'conflicting initial length');artifacts[f['bestPriorArtifactDigest']]=best
    positive={}
    for r in doc['rows']:
        s=r['selection'];m=r['measurement']['body'];o=r['ownership']['body'];effect=r['effectDigest']
        selection=digest(['lts.e01.priority-selection.v1',doc['priorityCutDigest'],effect,s])
        need(effect not in effects and is_digest(effect) and r['selectionDigest']==selection==m['selectionDigest']==o['selectionDigest'] and m['effectDigest']==o['effectDigest']==effect,'changed or duplicate shortening selection')
        need(integer(s['admittedFrom'],1)>last and integer(s['admittedThrough'],1)>=s['admittedFrom'] and s['claimDigest']==m['claimDigest']==f['claimDigest'] and s['targetId']==f['targetId'] and s['policyDigest']==pd,'invalid shortening chronology')
        effects.add(effect);last=s['admittedThrough'];artifact=s['artifactDigest'];length=integer(m['normalizedChars'],1)
        need(m['artifactDigest']==artifact and m['frontierDigest']==fd and m['metricDigest']==p['metricDigest'] and m['verificationDigest'] in s['verificationDigests'] and m['assurancePreserved'] is True and m['practicalBenefitVerified'] is True and (artifact not in artifacts or artifacts[artifact]==length),'unbound shortening measurement')
        artifacts[artifact]=length;old=best;best=min(best,length);next_value=curve(p,anchor,best);amount=next_value-current;current=next_value
        need((r['previousBestChars'],r['bestChars'],r['cumulativeMinor'],r['marginalMinor'])==(old,best,current,amount) and amount>=0,'incorrect marginal amount')
        source=digest(['lts.e01.marginal-source.v1',pd,fd,doc['priorityCutDigest'],selection,fact(r['measurement'],'e01-verified-comparison'),fact(r['ownership'],'e01-marginal-complete-ownership')]);need(source==r['sourceDigest'],'shortening source changed')
        ids=o['beneficiaries'];need(1<=len(ids)<=50 and ids==sorted(set(ids)) and all(a.startswith('github:') and a[7:].isdigit() and str(int(a[7:]))==a[7:] and 1<=int(a[7:])<=18446744073709551615 for a in ids) and o['ownership']==('sole' if len(ids)==1 else 'joint-equal-complete'),'invalid shortening ownership')
        if not amount:
            need(r['valuation'] is r['valuationDigest'] is r['accountingDigest'] is None,'zero marginal has a pool');continue
        need(amount>=len(ids),'nonpositive share')
        work='e01m:'+digest(['lts.e01.marginal-work.v1',f['scopeDigest'],effect]);unit=digest(['lts.e01.marginal-length-interval.v1',f['scopeDigest'],old,best]);q,rem=divmod(amount,len(ids))
        val={'policyId':'lts-e01-marginal-shadow','policyRevision':'fixture-e01-marginal-v1','policyDigest':pd,'ruleId':'e01-marginal-cumulative-v1','workId':work,'purposeId':MARGINAL,'band':'marginal','amountMinor':amount,'evidenceDigest':source,'achievementDigest':effect,'newUnits':[unit],
             'allocations':[{'beneficiaryId':a,'entitlementId':digest(['lts.expansion.entitlement.v1',work,a]),'minor':q+(i<rem)} for i,a in enumerate(ids)]}
        vd=digest(val);ad=digest(['lts.e01.marginal-accounting.v1',vd,source,doc['priorityCutDigest']]);need((r['valuation'],r['valuationDigest'],r['accountingDigest'])==(val,vd,ad),'marginal exact allocation or valuation changed');positive[vd]=r
    need(doc['totalMarginalMinor']==current-opening==sum(r['valuation']['amountMinor'] for r in positive.values()),'marginal total fails conservation')
    return positive

def verify_mixed(bundle,expected,export):
    """All originals in a sealed synthetic cut; no corrections/cut rotation.
    `expected` is independently retained exact old/new scorer input, not a
    reread of the journal. `export` is owner fixture read-only census.
    """
    doc=exact_bundle(bundle,'lts.recognition.unified-cut.v1')
    entries={r['valuationDigest']:r for r in doc['entries']};need(len(entries)==len(doc['entries']) and set(entries)==set(expected),'mixed candidate census differs')
    need(len({r['workId'] for r in entries.values()})==len(entries)==len({r['effectDigest'] for r in entries.values()}),'duplicate canonical origin')
    units={};totals=defaultdict(int);activity={};seen=set();origins={};outbox={o['movement_digest']:o for o in export['outbox']}
    need(len(outbox)==len(export['outbox'])==len(export['movements'])==len(entries),'mixed movement or outbox census incomplete')
    prevseq=0
    for row in sorted(export['movements'],key=lambda x:x['sequence']):
        k=row['valuation_digest'];e=entries[k];raw=expected[k]['payload'];v=json.loads(raw);a=row['authorization'];seq=integer(row['sequence'],1)
        need(seq>prevseq and k not in seen and row['payload']==raw and hash_text(raw)==k and row['previous_movement_digest'] is None and row['scorer_previous'] is None,'changed mixed movement or lineage');prevseq=seq;seen.add(k)
        need((row['work_id'],row['purpose_id'])==(e['workId'],e['purposeId'])==(v['workId'],v['purposeId']) and v['policyDigest']==e['policyDigest'],'mixed movement scope changed')
        need(a['valuation_digest']==k and a['evidence_digest']==e['accountingDigest']==expected[k]['accountingDigest'] and a['coverage']=='complete' and a['overlap']=='clear' and a['previous_movement_digest'] is None,'mixed authorization changed')
        md=hash_text(json.dumps(['automated-shadow-v1',a['id'],k,None]));ob=outbox.get(md)
        need(row['digest']==md and ob is not None and ob['movement_sequence']==seq and ob['projected_at'] is not None and datetime.fromisoformat(a['expires_at'].replace('Z','+00:00'))>datetime.fromisoformat(ob['recorded_at'].replace('Z','+00:00')),'mixed journal/outbox mismatch')
        origin={'achievement_digest':e['effectDigest'],'work_id':e['workId'],'valuation_digest':k,'movement_digest':md};origins[e['effectDigest']]=origin
        for u in unique_units(e['units']):
            need(u not in units,'overlapping mixed unit');units[u]=e['effectDigest']
        shares=v['allocations'];ids=[x['beneficiaryId'] for x in shares];amount=integer(v['amountMinor'],1);need(ids==sorted(set(ids)) and ids,'invalid allocations');q,rem=divmod(amount,len(ids))
        for i,s in enumerate(shares):
            delta=integer(s['minor'],1);need(delta==q+(i<rem),'incorrect share');totals[s['beneficiaryId']]+=delta;activity[(seq,s['beneficiaryId'])]=delta
    need(seen==set(entries),'unposted selected contribution')
    need({r['achievement_digest']:r for r in export['origins']}==origins and len(export['origins'])==len(origins),'global reservation census changed')
    need({r['unit_digest']:r['achievement_digest'] for r in export['units']}==units and len(export['units'])==len(units),'global unit census changed')
    need({(a['movement_sequence'],a['beneficiary_id']):a['delta_minor'] for a in export['activity']}==activity and len(export['activity'])==len(activity),'mixed activity differs')
    need({r['beneficiary_id']:r['amount_minor'] for r in export['totals']}==dict(totals) and len(export['totals'])==len(totals),'mixed totals differ')
    return {'movements':len(seen),'units':len(units),'balances':dict(totals),'totalMinor':sum(totals.values()),'earned':False}
