#!/usr/bin/env python3
"""Extend exact 307-test all-family original settlement baseline. Shadow only."""
from pathlib import Path,PurePosixPath
import datetime as dt,hashlib,importlib.util,json,os,shutil,stat,sys,tempfile,zipfile
HERE=Path(__file__).resolve().parent
BASE='7b89561ebeec8b0fd1d224c8a0363128371f9de8'
BASELINE_SHA='ec5efb224765e4e79a7cf55462aa579e1297018a2e22ad917f6d9660c5efdc89'
NEW={'ownership_preflight_node':21,'ownership_preflight_reference':19,'ownership_preflight_postgres':1}

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def unique(source,old,new):
    if source.count(old)!=1:raise ValueError('Qualified runner anchor differs: '+old[:100])
    return source.replace(old,new,1)

def verify():
    m=json.loads((HERE/'package-manifest.json').read_text())
    if m['base_revision']!=BASE:raise ValueError('Frozen base differs')
    for name,want in m['files'].items():
        p=PurePosixPath(name);q=HERE.joinpath(*p.parts)
        if p.is_absolute() or '..' in p.parts or q.is_symlink() or not q.is_file() or not q.resolve().is_relative_to(HERE) or sha(q)!=want:raise ValueError('Package integrity mismatch: '+name)
    files={p.relative_to(HERE).as_posix() for p in (HERE/'additions').rglob('*') if p.is_file() or p.is_symlink()}
    if files!={p for p in m['files'] if p.startswith('additions/')}:raise ValueError('Unexpected correction addition membership')
    if sha(HERE/'settlement-baseline.zip')!=BASELINE_SHA:raise ValueError('Qualified 307-test settlement archive changed')
    return len(m['files'])

def unpack(dest):
    seen=set();total=0
    with zipfile.ZipFile(HERE/'settlement-baseline.zip') as archive:
        for info in archive.infolist():
            p=PurePosixPath(info.filename)
            if p.is_absolute() or '..' in p.parts or not p.parts or p.parts[0]!='lts-all-family-settlement' or stat.S_ISLNK(info.external_attr>>16):raise ValueError('Unsafe nested baseline archive')
            if info.is_dir():continue
            total+=info.file_size
            if info.filename in seen or len(seen)>=256 or total>30*1024*1024:raise ValueError('Nested archive bound exceeded')
            seen.add(info.filename);q=dest.joinpath(*p.parts);q.parent.mkdir(parents=True,exist_ok=True)
            with archive.open(info) as inp,q.open('xb') as out:shutil.copyfileobj(inp,out)
    return (dest/'lts-all-family-settlement').resolve(strict=True)

def extend_runner(source):
    source=unique(source,'  import prepare_overlap_native',f"  for source in (Path({str(HERE)!r})/'additions',):\n   for src in sorted(source.rglob('*')):\n    if src.is_file():\n     q=root/src.relative_to(source);q.parent.mkdir(parents=True,exist_ok=True)\n     if q.exists() or q.is_symlink():raise Blocked('Unexpected existing correction addition: '+str(q))\n     shutil.copyfile(src,q)\n  import prepare_overlap_native")
    source=unique(source,'  EXPECTED.update(EXTRA_COUNTS)',f'  EXTRA_COUNTS.update({NEW!r})\n  EXPECTED.update(EXTRA_COUNTS)')
    source=unique(source,"   if kind in ('overlap_node','admission_node','correction_node','revision_node','universal_successor_node','revision_native_node'):","   if kind in ('overlap_node','admission_node','correction_node','revision_node','universal_successor_node','revision_native_node','ownership_preflight_node'):")
    source=unique(source,"'all_family_original_settlement_qualified':False,","'all_family_original_settlement_qualified':False,'all_family_ownership_preflight_qualified':False,'all_family_correction_writer_qualified':False,'e01_atomic_economic_replay_qualified':False,")
    source=unique(source,"  if args.offline_only:raise Blocked('Offline only: PostgreSQL and actual browser site NOT_RUN')","  phase('ownership_preflight_node',[node,'--test','tests/recognition-ownership-correction-preflight.test.mjs'])\n  phase('ownership_preflight_reference',[sys.executable,'-B','tests/test_recognition_all_family_correction_preflight.py'])\n  if args.offline_only:raise Blocked('Offline only: PostgreSQL and actual browser site NOT_RUN')")
    source=unique(source,"  result['overall']='PASS_LOCAL_ALL_FAMILY_ORIGINAL_SETTLEMENT';result['native_browser_qualified']=True;code=0","  phase('ownership_preflight_postgres',[sys.executable,'-B','tests/test_recognition_correction_preflight_postgres.py'])\n  result['all_family_ownership_preflight_qualified']=True\n  result['overall']='PASS_LOCAL_ALL_FAMILY_OWNERSHIP_PREFLIGHT';result['native_browser_qualified']=True;code=0")
    return source

def main():
    verify();os.umask(0o077)
    with tempfile.TemporaryDirectory(prefix='lts-all-family-correction-base-',dir='/tmp') as tmp:
        root=unpack(Path(tmp));sys.path.insert(0,str(root))
        spec=importlib.util.spec_from_file_location('qualified_settlement',root/'run_settlement.py');base=importlib.util.module_from_spec(spec);spec.loader.exec_module(base);base.verify()
        if base.HERE!=root:raise ValueError('Qualified settlement baseline directory identity differs')
        first=base.extend_runner
        def combined(s):return extend_runner(first(s))
        base.extend_runner=combined
        if '--verify-only' not in sys.argv and not any(x=='--output' or x.startswith('--output=') for x in sys.argv[1:]):
            stamp=dt.datetime.now(dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ');sys.argv.extend(['--output',str(HERE/('correction-preflight-results-'+stamp))])
        rc=base.main()
        if '--verify-only' in sys.argv:
            print(json.dumps({'status':'PASS_OWNERSHIP_PREFLIGHT_RUNNER_INTEGRITY_ONLY','new_phases':NEW,'full_target_tests':307+sum(NEW.values()),'all_family_ownership_preflight_qualified':False,'all_family_correction_writer_qualified':False,'e01_atomic_economic_replay_qualified':False,'universal_writer_activation_qualified':False,'earned':False},indent=2))
        return rc

if __name__=='__main__':
    try:sys.exit(main())
    except (OSError,ValueError) as exc:print('BLOCKED:',exc,file=sys.stderr);sys.exit(2)
