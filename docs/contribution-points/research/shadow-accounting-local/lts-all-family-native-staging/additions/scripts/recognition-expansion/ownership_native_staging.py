"""Deterministic native projection from an independently reconciled 057 snapshot.
No publication authority, endpoint, certificate or production write is created.
"""
from collections import defaultdict
import json, re
import journal_reconcile as jr
from all_family_correction_preflight import actor

POINT_STATUS = {'label':'Point status','detail':'Synthetic shadow movement. No award was issued.'}
SUMMARY = 'Synthetic ownership rehearsal. Historical allocations are decision records, not current balances. No award was issued.'
LABELS = ('Original ownership allocation', 'Corrected ownership allocation')
FAMILIES = {'expanded-recognition-shadow':'expanded:', 'mathematical:verified-impact':'mathematical:',
            'e02:checking-efficiency':'e02:', 'e01:marginal-shortening-shadow':'e01m:'}
RELATIONS = {'proves-exact-claim':('complete-proof','A01','Complete proof'),
             'refutes-exact-claim':('complete-proof','A01','Complete disproof'),
             'establishes-proper-subscope':('partial-result','A03','Partial result'),
             'discharges-verified-obligations':('reusable-lemma','A04','Reusable lemma'),
             'independently-discharge-by-verified-transfer':('research-transfer','C07','Research transfer')}

def encode(x):
    return json.dumps(x,ensure_ascii=False,separators=(',',':'),allow_nan=False)

def points(x):
    jr.need(type(x) is int and 0<x<=2**53-1,'invalid allocation amount')
    return f'{x//100}.{x%100:02d}'

def handle(a):
    jr.need(actor(a),'invalid synthetic beneficiary')
    return 'fixture-'+a[7:]

def allocation(v):
    amount=v['amountMinor'];points(amount);shares=v['allocations'];ids=[a['beneficiaryId'] for a in shares]
    jr.need(1<=len(ids)<=20 and ids==sorted(set(ids)) and all(actor(a) for a in ids),'invalid native allocation census')
    q,r=divmod(amount,len(ids))
    jr.need(q>0 and all(type(a['minor']) is int and a['minor']==q+(i<r) for i,a in enumerate(shares)),'invalid native equal shares')
    return [{'contributorId':a['beneficiaryId'],'amountMinor':a['minor']} for a in shares]

def category(record,names,witnesses):
    p=record['purposeId'];rule=record['current']['ruleId'];w=record['workId'];prefix=FAMILIES.get(p)
    jr.need(prefix is not None and re.fullmatch(re.escape(prefix)+r'[a-f0-9]{64}',w) is not None,'unsupported native work or purpose')
    if p=='expanded-recognition-shadow':
        match=re.fullmatch(r'expansion-([a-f][0-9]{2})-v1',rule)
        jr.need(match is not None and match[1].upper() in names,'unsupported expansion category')
        k=match[1].upper();return {'id':k,'title':names[k]}
    if p=='e02:checking-efficiency':
        jr.need(rule=='E02-matched-cpu-v1','wrong E02 rule');return {'id':'E02','title':'Checking efficiency'}
    if p=='e01:marginal-shortening-shadow':
        jr.need(rule=='e01-marginal-cumulative-v1' and record['current']['band']=='marginal','wrong E01 rule');return {'id':'E01','title':names['E01']}
    jr.need(rule=='mathematical-verified-units-v1' and w in witnesses,'missing mathematical comparison')
    comp=json.loads(witnesses[w]);jr.need(isinstance(comp,list) and len(comp)>=4 and comp[0]=='lts.mathematical-normalized-comparison.v1' and comp[3] in RELATIONS,'invalid mathematical comparison')
    route,k,title=RELATIONS[comp[3]];jr.need(comp[2]==route,'mathematical comparison route differs')
    return {'id':k,'title':title}

def native_records(snapshot,names,witnesses):
    jr.need(snapshot['schema']=='lts.recognition.ownership-read-rehearsal.v1' and snapshot['earned'] is False and snapshot['publicationAuthorized'] is False,'not a private synthetic snapshot')
    originals=snapshot['records'];work_ids=[r['workId'] for r in originals]
    jr.need(1<=len(originals)<=256 and work_ids==sorted(set(work_ids)),'incomplete or unordered snapshot')
    jr.need(set(witnesses)=={r['workId'] for r in originals if r['purposeId']=='mathematical:verified-impact'},'mathematical witness census differs')
    records=[];audience=set();totals=defaultdict(int);movement_ids=set();anchor=set();corrected=0
    for r in originals:
        v=r['current'];cat=category(r,names,witnesses);history=r['history'];n=len(history)
        jr.need(n in (1,2) and r['status']==('corrected' if n==2 else 'recognized') and r['earned'] is False and v==history[-1]['valuation'],'invalid native history head')
        ex=[];ev=[];parent=None;prior=None
        for i,h in enumerate(history):
            q=h['valuation'];md=h['movementDigest'];vd=q['resultDigest'];shares=allocation(q)
            jr.need(jr.is_digest(md) and jr.is_digest(vd) and md not in movement_ids and h['previousMovementDigest']==parent and (h['revisionDigest'] is None if i==0 else jr.is_digest(h['revisionDigest'])),'invalid native history lineage')
            if i:
                jr.need({k:x for k,x in q.items() if k not in ('allocations','evidenceDigest','resultDigest')}=={k:x for k,x in prior.items() if k not in ('allocations','evidenceDigest','resultDigest')} and q['allocations']!=prior['allocations'] and q['resultDigest']!=prior['resultDigest'] and q['evidenceDigest']!=prior['evidenceDigest'],'not an ownership-only correction')
            detail=f"{points(q['amountMinor'])} hypothetical points; allocations: "+', '.join(f"{a['contributorId']}={points(a['amountMinor'])}" for a in shares)+'.'
            jr.need(len(detail)<=800,'native history exceeds text bound')
            ex.append({'label':LABELS[i],'detail':detail});ev.append({'id':md,'label':LABELS[i],'summary':f'Exact movement {md}; valuation {vd}.','url':None})
            audience.update(a['contributorId'] for a in shares);movement_ids.add(md);parent=md;prior=q
        current=allocation(v);contributors=[{'id':a['contributorId'],'handle':handle(a['contributorId']),'role':'Current synthetic beneficiary'} for a in current]
        for a in current:totals[a['contributorId']]+=a['amountMinor']
        if r['purposeId']=='e02:checking-efficiency':anchor.add(v['policyDigest'])
        corrected+=n-1
        records.append({'id':r['workId'],'targetId':r['targetId'],'title':cat['title'],'summary':SUMMARY,'category':cat,
                        'capturedAt':r['capturedAt'],'status':r['status'],'provenance':'synthetic','contributors':contributors,'evidence':ev,
                        'valuation':{**{k:x for k,x in v.items() if k!='allocations'},'allocations':current,'explanation':ex+[POINT_STATUS]},
                        'accounting':'corrected' if n==2 else 'disabled','earned':False})
    jr.need(len(anchor)==1 and dict(totals)==snapshot['balances'] and sum(totals.values())==snapshot['totalMinor'],'native projection does not conserve the journal')
    policy=next(iter(anchor));jr.need(jr.is_digest(policy),'invalid native policy anchor')
    payload=encode(records);aud=encode(sorted(audience));manifest=jr.hash_text(payload);scope=jr.hash_text('local-shadow-publication:'+manifest+':'+policy+':'+aud)
    jr.need(len(payload.encode())<=4000000 and len(aud.encode())<=16000,'native stage exceeds bounds')
    return {'records':records,'payload':payload,'audience':aud,'manifest':manifest,'policy':policy,'scope':scope,'corrected':corrected,'totalMinor':snapshot['totalMinor'],'earned':False,'publicationAuthorized':False}

def verify_records(candidate,expected):
    jr.need(jr.canonical(candidate)==jr.canonical(expected),'native stage differs from exact journal projection')
    return candidate
