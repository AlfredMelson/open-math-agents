"""Private offline snapshot-to-evidence bridge. It has no upstream sender."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sqlite3
import sys

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
sys.path.insert(0,str(PROJECT/'universal-evidence-adapter'))
from adapter import canonical, connect, ingest, normalize, PROGRAMMES


PINS={
    'Mathematics':'lefttosolve2/open-math-agents@bcc5c6f0d2f2dddc91db5171c2ef8028c88a1a31',
    'Physics':'lefttosolve2/open-math-agents@bcc5c6f0d2f2dddc91db5171c2ef8028c88a1a31',
    'Biology':'lefttosolve-bio/left-to-solve-biology@a1e702c11e6f7395ca10764452a44cfefe2bf9a7',
}

def digest(data):
    return sha256(data).hexdigest()


def decode(raw, programme):
    packet=json.loads(raw)
    if packet.get('programme')!=programme or programme not in PROGRAMMES:
        raise ValueError('snapshot programme mismatch')
    schema=packet.get('snapshotVersion')
    if type(schema) is not int:
        raise ValueError('snapshot version must be integer')
    if schema==1 and packet.keys()=={'snapshotVersion','programme','events'}:
        records=packet['events']
    elif schema==2 and packet.keys()=={'snapshotVersion','programme','events','producerRevision'}:
        if packet['producerRevision']!=PINS[programme]:
            raise ValueError('source revision required')
        records=packet['events']
    else:
        raise ValueError('unsupported snapshot schema')
    if not isinstance(records,list) or not records:
        raise ValueError('empty snapshot')
    rows={}
    for record in records:
        if type(record.get('version')) is not int:
            raise ValueError('event version must be integer')
        normalize(record)
        if record['programme']!=programme:
            raise ValueError('foreign programme record')
        key=(record['kind'],record['id'])
        if key in rows and canonical(rows[key])!=canonical(record):
            raise ValueError('conflicting duplicate within snapshot')
        rows[key]=record
    return rows


def packets(manifest_path, manifest_sha, selected=None):
    data=manifest_path.read_bytes()
    if digest(data)!=manifest_sha:
        raise ValueError('manifest differs from reviewed digest')
    manifest=json.loads(data)
    if type(manifest.get('version')) is not int or manifest['version']!=1:
        raise ValueError('unsupported manifest schema')
    directory=manifest_path.resolve().parent
    for entry in manifest['snapshots']:
        if selected and entry['programme']!=selected:
            continue
        path=(directory/entry['file']).resolve()
        if path.parent!=directory:
            raise ValueError('snapshot outside reviewed directory')
        raw=path.read_bytes()
        if digest(raw)!=entry['sha256']:
            raise ValueError('snapshot digest mismatch')
        yield entry['sha256'],entry['programme'],decode(raw,entry['programme'])


def apply(db, snapshot_id, programme, rows):
    # The V1 event transaction commits before the checkpoint. Repeating the
    # exact snapshot after a crash in between creates no second evidence row.
    added=ingest(db, rows.values(), trusted=True)
    with db:
        db.execute('INSERT OR IGNORE INTO snapshot_commit VALUES (?,?,?)',
                   (snapshot_id,programme,len(rows)))
    return added


def reconcile(db, expected_packets):
    correct_identity = db.execute('PRAGMA application_id').fetchone()[0] == 0x4C545332
    missing_packets=[]
    expected={}
    expected_digests=set()
    for snapshot_id,programme,rows in expected_packets:
        expected_digests.add(snapshot_id)
        checkpoint=db.execute('SELECT programme,count FROM snapshot_commit WHERE digest=?',(snapshot_id,)).fetchone()
        if checkpoint!=(programme,len(rows)):
            missing_packets.append(snapshot_id)
        for key,row in rows.items():
            body=canonical(row)
            if key in expected and expected[key]!=body:
                raise ValueError('conflicting source manifests')
            expected[key]=body
    actual={(kind,key):(body,reviewed,programme,filing) for kind,key,body,reviewed,programme,filing in
            db.execute('SELECT kind,id,body,trusted,programme,filing FROM event')}
    stored_digests={r[0] for r in db.execute('SELECT digest FROM snapshot_commit')}
    expected_artifacts=set()
    for body in expected.values():
        payload=json.loads(body)['payload']
        expected_artifacts.update(payload[key] for key in ('artifact','checkedArtifact') if payload.get(key))
    stored_artifacts={r[0] for r in db.execute('SELECT digest FROM artifact')}
    extra_checkpoints=sorted(stored_digests-expected_digests)
    artifact_mismatch=sorted(expected_artifacts ^ stored_artifacts)
    missing=set(expected)-set(actual)
    extra=set(actual)-set(expected)
    mismatched=set()
    for key in expected.keys() & actual.keys():
        row=json.loads(expected[key])
        if actual[key]!=(expected[key],1,row['programme'],row['payload'].get('filing')):
            mismatched.add(key)
    return {'expected':len(expected),'actual':len(actual),'missing':sorted(missing),
            'extra':sorted(extra),'mismatched':sorted(mismatched),
            'missingCheckpoints':missing_packets,'extraCheckpoints':extra_checkpoints,
            'artifactMismatch':artifact_mismatch,
            'shadowIdentityMatches':correct_identity,
            'complete':correct_identity and not (missing or extra or mismatched or missing_packets or extra_checkpoints or artifact_mismatch)}


def open_shadow(path):
    if path.is_symlink():
        raise ValueError('shadow database may not be a symlink')
    guard=sqlite3.connect(path,timeout=10)
    try:
        with guard:
            guard.execute('BEGIN IMMEDIATE')
            app_id=guard.execute('PRAGMA application_id').fetchone()[0]
            tables=guard.execute("SELECT count(*) FROM sqlite_schema WHERE name NOT LIKE 'sqlite_%'").fetchone()[0]
            if app_id!=0x4C545332:
                if app_id or tables:
                    raise ValueError('not a V2 shadow database')
                guard.execute(f'PRAGMA application_id={0x4C545332}')
    finally:
        guard.close()
    db=connect(path)
    db.execute('PRAGMA busy_timeout=10000')
    db.execute('''CREATE TABLE IF NOT EXISTS snapshot_commit (
                  digest TEXT PRIMARY KEY, programme TEXT NOT NULL, count INTEGER NOT NULL
                  ) WITHOUT ROWID''')
    return db


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=['apply','reconcile'])
    parser.add_argument('manifest',type=Path)
    parser.add_argument('database',type=Path)
    parser.add_argument('--reviewed-manifest-sha256',required=True)
    parser.add_argument('--programme',choices=sorted(PROGRAMMES),help='apply one independently scheduled lane')
    args=parser.parse_args()
    if args.programme and args.action!='apply':
        parser.error('reconcile requires the full reviewed manifest')
    expected=list(packets(args.manifest,args.reviewed_manifest_sha256,args.programme))
    if not expected:
        parser.error('no reviewed packet for requested programme')
    if args.action=='apply':
        with open_shadow(args.database) as db:
            report={'inserted':sum(apply(db,*packet) for packet in expected)}
    else:
        with sqlite3.connect(args.database.resolve().as_uri()+'?mode=ro',uri=True) as db:
            report=reconcile(db,expected)
    print(json.dumps(report,indent=2,sort_keys=True))
    return 0 if report.get('complete',True) else 2


if __name__=='__main__':
    sys.exit(main())
