"""Independent retained-input replay of overlapping *original* shadow cuts.
Pending reservations are distinct from posted movements. No signatures minted,
no write APIs. Existing exact mixed-wire and marginal arithmetic are reused.
"""
from copy import deepcopy
from collections import defaultdict
from journal_reconcile import need, integer, hash_text, digest, canonical, exact_json, unique_units, is_digest, fact
from unified_reconcile import exact_bundle, marginal
from rotating_reconcile import retained_valuation, verify_rotating

EXP='expanded-recognition-shadow'
MARGINAL='e01:marginal-shortening-shadow'

def priority_identity(s):
    return tuple(s[k] for k in ('actorId','artifactDigest','claimDigest','targetId','admittedFrom','admittedThrough','policyDigest'))

def selected_from_pin(pin):
    p=exact_bundle(pin,'lts.recognition.overlap-priority.v1')
    cut=p['cut']['body'];schedule=p['schedule']['body'];through=integer(p['through'],1);now=integer(p['asOf'],through)
    need(fact(p['cut'],'priority-source-cut')==p['priorityCutDigest'] and fact(p['schedule'],'priority-policy-schedule')==p['scheduleDigest'] and
         all(cut[k]==p[k] for k in ('repositoryId','scopeDigest','clockDomainDigest','through','scheduleDigest','channels')) and cut['complete'] is True and
         schedule['clockDomainDigest']==p['clockDomainDigest'],'priority source cut or schedule changed')
    need([c['channel'] for c in p['channels']]==['github-pr','registered-branch','site-receipt'] and all(c['complete'] is True and through<=integer(c['through'],1)<=now for c in p['channels']),'incomplete channel census')
    windows=schedule['intervals'];need(bool(windows) and len(windows)<=64,'invalid policy schedule')
    for i,w in enumerate(windows):
        need(integer(w['from'],1)<integer(w['before'],1) and is_digest(w['policyDigest']) and (i==0 or windows[i-1]['before']<=w['from']),'invalid policy interval')
    seen={};members=[];groups=defaultdict(list);coordinates=set();artifact_effect={};artifact_verdict={}
    for row in p['admissions']:
        a,v,e=(row[k]['body'] for k in ('admission','verdict','effect'))
        aid=fact(row['admission'],'priority-admission:'+a['channel']);need(row['id']==aid and aid not in seen and a['live'] is True and a['channel'] in ('github-pr','registered-branch','site-receipt') and all(a[k]==p[k] for k in ('repositoryId','scopeDigest','clockDomainDigest')),'invalid retained admission')
        coordinate=(a['channel'],a['sourceId'],a['revisionDigest']);need(coordinate not in coordinates,'conflicting admission coordinate');coordinates.add(coordinate)
        seen[aid]=row;members.append(digest(['lts.priority.entry.v1',{k:row[k] for k in ('admission','verdict','effect')}]))
        start=integer(a['admittedFrom'],1);end=integer(a['admittedThrough'],start,through)
        need(v['admissionDigest']==aid and v['artifactDigest']==a['artifactDigest'] and v['claimDigest']==a['claimDigest'] and e['admissionDigest']==aid and e['verdictDigest']==fact(row['verdict'],'priority-verdict') and v['status'] in ('verified','invalid','unresolved') and e['relationship'] in ('established','possible','unknown') and e['claimant'] in ('eligible','ineligible','unresolved'),'changed admission evidence')
        fact(row['effect'],'priority-semantic-effect')
        if v['status']=='unresolved':need(v['checkedAt'] is None and v['verificationDigest'] is None,'unresolved verdict has checked evidence')
        else:need(integer(v['checkedAt'],end,now) and is_digest(v['verificationDigest']),'invalid verdict evidence')
        excluded=v['status']=='invalid' or e['claimant']=='ineligible';effect=e['effectDigest'];eligible=v['status']=='verified' and e['relationship']=='established' and e['claimant']=='eligible'
        key=(a['artifactDigest'],a['claimDigest'],a['targetId'])
        if v['status']!='unresolved':
            need(artifact_verdict.setdefault(key,v['status'])==v['status'],'contradictory exact verdict')
        if not excluded:
            need(is_digest(effect) and artifact_effect.setdefault(key,effect)==effect,'unresolved or conflicting exact effect')
            groups[effect].append((a,v,aid,eligible))
    need(0<len(seen)<=256 and sorted(members)==cut['members'],'admission membership differs')
    selected={}
    for effect,rows in groups.items():
        candidates=defaultdict(list)
        for a,v,aid,ok in rows:
            if ok:candidates[(a['actorId'],a['artifactDigest'],a['claimDigest'],a['targetId'])].append((a,v,aid))
        bounds={key:(min(a['admittedFrom'] for a,v,aid in vals),min(a['admittedThrough'] for a,v,aid in vals)) for key,vals in candidates.items()}
        winners=[key for key,(start,end) in bounds.items() if all(key==other or end<other_start for other,(other_start,_) in bounds.items()) and not any(not ok and a['admittedFrom']<=end for a,v,aid,ok in rows)]
        if len(winners)!=1:continue
        key=winners[0];start,end=bounds[key];policy=next((x['policyDigest'] for x in windows if x['from']<=start and end<x['before']),None)
        if policy is None:continue
        vals=candidates[key]
        selected[effect]={**dict(zip(('actorId','artifactDigest','claimDigest','targetId'),key)),'admittedFrom':start,'admittedThrough':end,'policyDigest':policy,'admissionDigests':sorted(aid for a,v,aid in vals),'verificationDigests':sorted(set(v['verificationDigest'] for a,v,aid in vals)),'verificationTimes':sorted(v['checkedAt'] for a,v,aid in vals)}
    decisions=[d for d in p['decisions'] if d['status']=='priority-selected'];need(len(decisions)==len(selected) and {d['effectDigest']:d['selection'] for d in decisions}==selected,'independently selected admission differs')
    return p,seen,selected

def verify_pins(pins,cuts):
    need(len(pins)==len(cuts) and bool(pins),'missing priority chain')
    previous=None;reserved={};units=set();works=set();values=set();entries={}
    for pin,bundle in zip(pins,cuts):
        p,admissions,selected=selected_from_pin(pin);doc=exact_bundle(bundle,'lts.recognition.unified-cut.v1')
        need(doc['censusDigest']==digest(['lts.overlap.census.v1',pin['digest'],doc['entries']]),'unified cut not bound to retained priority pin')
        if previous:
            old_digest,old,old_admissions=previous
            need(p['parentPriorityDigest']==old_digest and all(old[k]==p[k] for k in ('repositoryId','scopeDigest','clockDomainDigest','scheduleDigest')) and p['through']>old['through'] and p['asOf']>=old['asOf'] and all(a['through']<=b['through'] for a,b in zip(old['channels'],p['channels'])),'priority continuity frontier changed')
            for k,row in old_admissions.items():
                need(k in admissions,'prior admission omitted');n=admissions[k];a,b=row['effect']['body'],n['effect']['body']
                need(row['admission']==n['admission'] and (row['verdict']['body']['status']=='unresolved' or row['verdict']==n['verdict']) and (a['effectDigest'] is None or a['effectDigest']==b['effectDigest']) and (a['relationship']!='established' or b['relationship']=='established') and (a['claimant']=='unresolved' or a['claimant']==b['claimant']),'prior admission or verdict changed')
            need(all(k in old_admissions or r['admission']['body']['admittedFrom']>old['through'] for k,r in admissions.items()),'backdated admission')
        else:need(p['parentPriorityDigest'] is None,'opening parent must be empty')
        for effect,s in reserved.items():need(effect in selected and priority_identity(selected.pop(effect))==priority_identity(s),'reserved selected admission changed')
        for e in doc['entries']:
            effect=e['effectDigest'];vd=e['valuationDigest'];u=unique_units(e['units']);need(e['workId'] not in works and effect not in entries and vd not in values and not u.intersection(units),'prior reserved effect or unit overlap')
            if e['purposeId']==EXP:
                need(effect in selected and selected.pop(effect)==e['selection'] and e['priorityCutDigest']==p['priorityCutDigest'],'candidate priority changed');reserved[effect]=e['selection']
            else:need(previous is None,'new incumbent or marginal cut outside overlap scope')
            entries[effect]=(bundle['digest'],e);values.add(vd);works.add(e['workId']);units|=u
        need(not selected,'selected effect omitted');previous=(pin['digest'],p,admissions)
    return {e['valuationDigest']:(cut,e) for cut,e in entries.values()}

def verify_overlap(cuts,pins,expected,export,marginal_bundle=None):
    entries=verify_pins(pins,cuts);need(set(entries)==set(expected),'retained candidate census differs')
    order=[c['digest'] for c in cuts];need(len(order)==len(set(order)) and export['active_cut']==order[-1],'active overlap cut changed')
    marginal_rows=marginal(marginal_bundle) if marginal_bundle else {}
    need(set(marginal_rows)=={vd for vd,(_,e) in entries.items() if e['purposeId']==MARGINAL},'marginal retained input incomplete')
    for vd,(cut,e) in entries.items():
        v=retained_valuation(expected[vd]['payload'],expected[vd]['payload'],vd,e['purposeId'])
        need((v['workId'],v['purposeId'],v['policyDigest'],expected[vd]['accountingDigest'])==(e['workId'],e['purposeId'],e['policyDigest'],e['accountingDigest']),'reserved value differs')
        if e['purposeId']==MARGINAL:need(v==marginal_rows[vd]['valuation'],'marginal arithmetic differs')
        if e['purposeId']==EXP:
            for a in v['allocations']:
                need(a['entitlementId']==digest(['lts.expansion.entitlement.v1',v['workId'],a['beneficiaryId']]),'expanded entitlement differs')
    rows=sorted(export['movements'],key=lambda r:r['sequence']);seen={r['valuation_digest'] for r in rows}
    need(len(rows)==len(seen) and seen<=set(entries),'unknown or duplicate movement')
    links=export['overlap_links'];by_parent={l['parent_cut']:l for l in links};need(len(links)==len(by_parent)==len(order)-1,'overlap successor link census differs')
    last=0
    for i,cut in enumerate(order[:-1]):
        link=by_parent[cut];n=integer(link['opening_count'],last,len(rows));prefix=rows[:n]
        need(link['successor_cut']==order[i+1] and is_digest(link['opening_digest']) and link['opening_tail']==(prefix[-1]['digest'] if prefix else None) and all(entries[r['valuation_digest']][0] in order[:i+1] for r in prefix),'overlap opening checkpoint or future movement differs');last=n
    actual_pins={x['unified_cut']:(x['digest'],x['parent_digest'],x['wire']) for x in export['priority_pins']}
    need(len(actual_pins)==len(pins)==len(export['priority_pins']) and actual_pins=={c['digest']:(p['digest'],exact_json(p['wire'])['parentPriorityDigest'],p['wire']) for p,c in zip(pins,cuts)},'persisted admission chain changed')
    need({r['valuation_digest']:(r['cut_digest'],r['entry']) for r in export['reserved_entries']}==entries and len(export['reserved_entries'])==len(entries),'persistent reservation census changed')
    expected_units={(cut,u,vd) for vd,(cut,e) in entries.items() for u in e['units']}
    need({(r['cut_digest'],r['unit_digest'],r['valuation_digest']) for r in export['reserved_units']}==expected_units and len(export['reserved_units'])==len(expected_units),'pending reserved unit census changed')
    auth={r['authorization_id']:(r['cut_digest'],r['valuation_digest']) for r in export['bound_authorizations']}
    need(len(auth)==len(export['bound_authorizations']) and all(vd in entries and cut==entries[vd][0] for cut,vd in auth.values()) and all(auth.get(r['authorization']['id'])==(entries[r['valuation_digest']][0],r['valuation_digest']) for r in rows),'authorization crossed cuts')
    # Reuse the qualified exact accounting replay for the *posted subset*,
    # ignoring the drained ordering restriction only after checking actual links.
    merged=exact_json(cuts[0]['wire']);merged['entries']=[entries[k][1] for k in sorted(seen)];raw=canonical(merged);synthetic={'wire':raw,'digest':hash_text(raw)}
    accounting=deepcopy(export);accounting['rotation_links']=[];accounting['active_cut']=synthetic['digest']
    audit=verify_rotating([synthetic],{k:expected[k] for k in seen},accounting)
    return {**audit,'cuts':len(order),'reserved':len(entries),'pending':len(entries)-len(seen),'earned':False}
