"""Private offline contribution-evidence index. Inputs are read-only JSONL."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sqlite3

KINDS = {'filing','attempt','result','role','relation','review','custody'}
PROGRAMMES = {'Mathematics','Physics','Biology'}
GATES = ('submission','verification','acceptance','benefit','priority','attribution','valuation','accounting')
OUTCOMES = {'kernel-accepted','compile-accepted','certified-bound','reproducible','needs-review',
            'fault','timeout','rejected','skipped','unknown'}
DIGEST = re.compile(r'[0-9a-f]{64}')


def canonical(record):
    return json.dumps(record, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode()


def receipt(entry, source):
    """Project a verified upstream receipt record; do not infer a terminal from landing."""
    return {'version':1,'kind':'filing','id':f'lts-receipt:{entry["seq"]}',
            'programme':'Mathematics','source':source,
            'payload':{'member':entry['path'],'artifact':entry['sha256'],'gitBlob':entry['gitBlob'],
                       'originalTime':entry['receivedAt'],'clock':'signed-receipt',
                       'filer':entry['handle'],'receiptEntryHash':entry['entryHash'],
                       'submission':entry['submission']}}


def normalize(record):
    if (set(record) != {'version','kind','id','programme','source','payload'}
        or record['version']!=1 or record['kind'] not in KINDS
        or record['programme'] not in PROGRAMMES or not record['id']
        or not isinstance(record['payload'],dict)):
        raise ValueError('unsupported evidence envelope')
    source=record['source']
    if not isinstance(source,dict) or not source.get('locator') or not DIGEST.fullmatch(source.get('sha256','')):
        raise ValueError('provenance locator and SHA-256 required')
    kind=record['kind']
    payload=record['payload']
    if kind=='attempt' and (not payload.get('filing') or payload.get('outcome') not in OUTCOMES):
        raise ValueError('unsupported attempt')
    for key in ('artifact','checkedArtifact','dependencyDigest'):
        if payload.get(key) is not None and not DIGEST.fullmatch(payload[key]):
            raise ValueError(f'invalid {key}')
    if kind=='relation' and payload.get('type') not in {'equivalent','reuse','distinct-consumer','dependency'}:
        raise ValueError('unsupported relationship')
    return record


def connect(path):
    db=sqlite3.connect(path)
    db.executescript('''
    PRAGMA foreign_keys=ON;
    CREATE TABLE IF NOT EXISTS artifact (digest TEXT PRIMARY KEY) WITHOUT ROWID;
    CREATE TABLE IF NOT EXISTS event (
       kind TEXT NOT NULL, id TEXT NOT NULL, programme TEXT NOT NULL,
       filing TEXT, body BLOB NOT NULL, trusted INTEGER NOT NULL CHECK(trusted IN (0,1)),
       PRIMARY KEY(kind,id)
    ) WITHOUT ROWID;
    CREATE INDEX IF NOT EXISTS by_filing ON event(filing);
    ''')
    return db


def ingest(db, records, *, trusted=False):
    inserted=0
    with db:
        db.execute('BEGIN IMMEDIATE')
        for record in records:
            record=normalize(record)
            body=canonical(record)
            k,i=record['kind'],record['id']
            payload=record['payload']
            prior=db.execute('SELECT body,trusted FROM event WHERE kind=? AND id=?',(k,i)).fetchone()
            if prior:
                if prior[0]!=body:
                    raise ValueError(f'identical evidence key with different bytes: {k}/{i}')
                if trusted and not prior[1]:
                    db.execute('UPDATE event SET trusted=1 WHERE kind=? AND id=?',(k,i))
                continue
            for key in ('artifact','checkedArtifact'):
                if payload.get(key):
                    db.execute('INSERT OR IGNORE INTO artifact VALUES (?)',(payload[key],))
            db.execute('INSERT INTO event VALUES (?,?,?,?,?,?)',(k,i,record['programme'],payload.get('filing'),body,int(trusted)))
            inserted+=1
    return inserted


def decisions(db, filing_id):
    row=db.execute("SELECT body,trusted FROM event WHERE kind='filing' AND id=?",(filing_id,)).fetchone()
    if not row:
        raise KeyError(filing_id)
    filing=json.loads(row[0])
    member=filing['payload']
    out={g:'unresolved' for g in GATES}
    out['submission']='recorded'
    observed=[(json.loads(r[0]),bool(r[1])) for r in db.execute(
        'SELECT body,trusted FROM event WHERE filing=? AND programme=? ORDER BY kind,id',
        (filing_id,filing['programme']))]
    related=[record|{'sourceReviewed':trusted} for record,trusted in observed]
    attempts=[]
    for record,trusted in observed:
        if record['kind']!='attempt':
            continue
        data=record['payload']
        binding='unresolved'
        if member.get('artifact') and data.get('checkedArtifact'):
            binding='mismatch' if member['artifact']!=data['checkedArtifact'] else 'body-only'
            if binding=='body-only' and member.get('revision') and data.get('submittedRevision'):
                if member['revision']!=data['submittedRevision']:
                    binding='mismatch'
                elif trusted and row[1]:
                    binding='exact-submission-body'
                    checked=data.get('checkedRevision')
                    if checked and checked!=member['revision'] and data.get('checkedSnapshotBinding')!='artifact-and-run-log':
                        binding='checked-snapshot-unresolved'
            elif binding=='body-only' and trusted and row[1] and member.get('clock')=='signed-receipt':
                binding='exact-signed-member-body'
        attempts.append({'id':record['id'],'binding':binding,'sourceReviewed':trusted,'outcome':data['outcome'],
                         'executionContext': 'recorded' if trusted and data.get('checkedRevision') and data.get('dependencyDigest') else 'unresolved'})
    if attempts:
        out['verification']='observations-recorded'
    results={r['payload'].get('status') for r,trusted in observed if trusted and row[1] and r['kind']=='result'
             and r['payload'].get('authority')=='recorded-trusted-result' and member.get('artifact')
             and r['payload'].get('artifact')==member['artifact']} & {'accepted','rejected','withdrawn'}
    if results:
        out['acceptance']='scoped-result-observed' if len(results)==1 else 'conflicting-results-observed'
    effects={}
    for record,trusted in observed:
        item=record['payload']
        finding=item.get('decision')
        if (trusted and row[1] and record['kind']=='review' and item.get('independent') is True
            and item.get('effectKey') and item.get('reviewer') and item.get('scope')
            and member.get('artifact') and item.get('artifact')==member['artifact']
            and finding in {'distinct-benefit','equivalent-benefit'}):
            effects.setdefault(item['effectKey'],set()).add(finding)
    effect_findings={key:sorted(value) for key,value in sorted(effects.items())}
    if effects:
        findings=set().union(*effects.values())
        if any(len(value)>1 for value in effects.values()):
            out['benefit']='disputed'
        else:
            out['benefit']=next(iter(findings))+'-observed' if len(findings)==1 else 'multiple-scoped-findings-observed'
    roles=[r for r in related if r['kind']=='role']
    if any(r['payload'].get('status')=='disputed' for r in roles):
        out['attribution']='disputed'
    elif roles:
        out['attribution']='roles-observed'
    return {'filing':filing|{'sourceReviewed':bool(row[1])},'decisions':out,'attempts':attempts,'effectFindings':effect_findings,'related':related}


def jsonl(path):
    with open(path) as f:
        for line in f:
            if line.strip():
                yield json.loads(line)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('database',type=Path)
    sub=parser.add_subparsers(dest='command',required=True)
    load=sub.add_parser('ingest')
    load.add_argument('source',type=Path)
    load.add_argument('--reviewed-sha256',help='exact digest approved for trusted offline import')
    view=sub.add_parser('show')
    view.add_argument('filing')
    args=parser.parse_args()
    if args.command=='ingest':
        data=args.source.read_bytes()
        if args.reviewed_sha256 and sha256(data).hexdigest()!=args.reviewed_sha256:
            parser.error('reviewed input digest mismatch')
        with connect(args.database) as db:
            result={'inserted':ingest(db,(json.loads(line) for line in data.splitlines() if line.strip()),
                                      trusted=bool(args.reviewed_sha256))}
    else:
        with sqlite3.connect(args.database.resolve().as_uri()+'?mode=ro', uri=True) as db:
            result=decisions(db,args.filing)
    print(json.dumps(result,sort_keys=True,indent=2))


if __name__=='__main__':
    main()
