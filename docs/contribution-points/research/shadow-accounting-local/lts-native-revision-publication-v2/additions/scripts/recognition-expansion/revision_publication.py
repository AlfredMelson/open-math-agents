"""Build public *current heads* only, from independently replayed revision evidence.
The existing journal and outbox remain authoritative. Never expose raw receipts.
"""
from collections import defaultdict
from datetime import datetime, timezone
import journal_reconcile as jr
import revision_reconcile as rr
from native_publication import same_authorization


def points(minor):
    jr.need(type(minor) is int and minor >= 0, 'invalid historical amount')
    return f'{minor // 100}.{minor % 100:02d}'


def valuation_view(v, vd):
    return {**{k:v[k] for k in ('amountMinor','band','policyRevision','policyDigest','evidenceDigest','ruleId')},
            'resultDigest':vd,'allocations':[{'contributorId':s['beneficiaryId'],'amountMinor':s['minor']} for s in v['allocations']]}


def public_history(rows):
    """The SQL reader independently constructs the same bounded exact history."""
    jr.need(2 <= len(rows) <= 7, 'revision history outside native review bound')
    explanation=[]; evidence=[]; people=set(); parent=None
    for n,m in enumerate(rows):
        v=jr.exact_json(m['payload']);vd=m['valuation_digest'];md=m['digest']
        jr.need(jr.hash_text(m['payload'])==vd and m['previous_movement_digest']==parent,'public history bytes or predecessor changed')
        label='Original hypothetical award' if n==0 else f'Revision {n}'
        shares=', '.join(f"{a['beneficiaryId']}={points(a['minor'])}" for a in v['allocations']) or 'none'
        people.update(a['beneficiaryId'] for a in v['allocations'])
        detail=f"{points(v['amountMinor'])} hypothetical points; allocations: {shares}."
        jr.need(len(detail)<=800,'history presentation outside native text bound')
        explanation.append({'label':label,'detail':detail})
        evidence.append({'id':md,'label':label,'summary':f'Exact movement {md}; valuation {vd}.','url':None})
        parent=md
    jr.need(1<=len(people)<=20,'history audience outside native review bound')
    explanation.append({'label':'Point status','detail':'Synthetic shadow movement. No award was issued.'})
    return explanation,evidence,sorted(people)


class RevisionPublication:
    def __init__(self,fixture,other_bundles,exporter,actors,names):
        self.fixture=fixture;self.other_bundles=list(other_bundles);self.exporter=exporter
        self.actors=dict(actors);self.names=dict(names);self.committed=[]
        self.originals={}
        for b in (fixture['bundle'],*self.other_bundles):
            for d,e in jr.verify_bundle(b)['entries'].items():
                jr.need(e['valuation']['workId'] not in self.originals,'duplicate work in publication custody')
                self.originals[e['valuation']['workId']]=e

    def audit(self,export):
        return rr.audit_movements(self.fixture['bundle'],self.committed,self.fixture['originalMovement'],export,self.other_bundles)

    def snapshot(self):
        export=self.exporter();audit=self.audit(export);by=defaultdict(list)
        for row in sorted(export['movements'],key=lambda x:x['sequence']):by[row['work_id']].append(row)
        outbox={r['movement_digest']:r for r in export['outbox']};records=[]
        for work,rows in sorted(by.items()):
            e=self.originals[work];head=rows[-1];v=jr.exact_json(head['payload']);cat=e['category'];revised=len(rows)>1
            if revised:ex,ev,ids=public_history(rows)
            else:
                ex=[{'label':'Point status','detail':'Synthetic shadow movement. No award was issued.'}];ev=[];ids=[a['beneficiaryId'] for a in v['allocations']]
            jr.need(all(a in self.actors for a in ids),'history crosses approved audience')
            when=datetime.fromisoformat(outbox[rows[0]['digest']]['recorded_at'].replace('Z','+00:00')).astimezone(timezone.utc).isoformat(timespec='seconds').replace('+00:00','Z')
            records.append({'id':work,'targetId':e['targetId'],'title':self.names[cat],
                'summary':'Independently reconciled synthetic correction history. No award was issued.' if revised else 'Synthetic independently reconciled original. No award was issued.',
                'category':{'id':cat,'title':self.names[cat]},'capturedAt':when,'status':'corrected' if revised else 'recognized','provenance':'synthetic',
                'contributors':[{'id':a,'handle':self.actors[a],'role':'Synthetic beneficiary in recorded history' if revised else 'Synthetic fixture beneficiary'} for a in ids],
                'evidence':ev,'valuation':{**valuation_view(v,head['valuation_digest']),'explanation':ex},'accounting':'corrected' if revised else 'disabled','earned':False})
        jr.need(sum(r['valuation']['amountMinor'] for r in records)==audit['totalMinor'],'published heads do not conserve journal')
        return records,audit

    def __call__(self,sources,cut):
        # Every certificate checks the full authoritative journal. No per-page
        # trust, no current-head filtering before replaying historical deltas.
        export=self.exporter();self.audit(export);by={m['digest']:m for m in export['movements']}
        if cut['base_generation'] is None:jr.need({r['movement_digest'] for r in sources}==set(by),'opening revision publication census differs')
        def exact(row,value):
            m=by.get(row['movement_digest'])
            jr.need(m is not None and row['payload']==m['payload'] and jr.exact_json(m['payload'])==value and row['valuation_digest']==m['valuation_digest'] and row['sequence']==m['sequence'] and row['work_id']==m['work_id'] and row['purpose_id']==m['purpose_id'] and row['previous_movement_digest']==m['previous_movement_digest'] and row['scorer_previous']==m['scorer_previous'] and same_authorization(row['authorization'],m['authorization']) and row['expiry_passed_at_recording'] is False,'native revision source differs from independent replay')
            return value['amountMinor']
        for row in sources:exact(row,jr.exact_json(row['payload']))
        return exact
