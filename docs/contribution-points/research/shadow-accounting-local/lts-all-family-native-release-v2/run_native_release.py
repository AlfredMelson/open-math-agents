#!/usr/bin/env python3
"""Extend the exact 416-test staging baseline. One certified native shadow cut only."""
from pathlib import Path,PurePosixPath
import datetime as dt,hashlib,importlib.util,json,os,shutil,stat,sys,tempfile,zipfile
HERE=Path(__file__).resolve().parent
BASE='7b89561ebeec8b0fd1d224c8a0363128371f9de8'
BASELINE_SHA='6d1722e05199a0690b63b8a81669c1498a390f3635d1fa7e1e8abae2d14fa60d'
NEW={'ownership_release_reference':22,'ownership_release_model':20,'ownership_native_release_postgres':1}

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
    if files!={p for p in m['files'] if p.startswith('additions/')}:raise ValueError('Unexpected native release addition membership')
    if sha(HERE/'native-staging-baseline.zip')!=BASELINE_SHA:raise ValueError('Qualified 416-test native staging archive changed')
    return len(m['files'])

def unpack(dest):
    seen=set();total=0
    with zipfile.ZipFile(HERE/'native-staging-baseline.zip') as archive:
        for info in archive.infolist():
            p=PurePosixPath(info.filename)
            if p.is_absolute() or '..' in p.parts or not p.parts or p.parts[0]!='lts-all-family-native-staging' or stat.S_ISLNK(info.external_attr>>16):raise ValueError('Unsafe nested baseline archive')
            if info.is_dir():continue
            total+=info.file_size
            if info.filename in seen or len(seen)>=256 or total>30*1024*1024:raise ValueError('Nested archive bound exceeded')
            seen.add(info.filename);q=dest.joinpath(*p.parts);q.parent.mkdir(parents=True,exist_ok=True)
            with archive.open(info) as inp,q.open('xb') as out:shutil.copyfileobj(inp,out)
    return (dest/'lts-all-family-native-staging').resolve(strict=True)

def extend_runner(source):
    source=unique(source,'  import prepare_overlap_native',f"  for source in (Path({str(HERE)!r})/'additions',):\n   for src in sorted(source.rglob('*')):\n    if src.is_file():\n     q=root/src.relative_to(source);q.parent.mkdir(parents=True,exist_ok=True)\n     if q.exists() or q.is_symlink():raise Blocked('Unexpected existing native release addition: '+str(q))\n     shutil.copyfile(src,q)\n  import prepare_overlap_native")
    source=unique(source,'  EXPECTED.update(EXTRA_COUNTS)',f'  EXTRA_COUNTS.update({NEW!r})\n  EXPECTED.update(EXTRA_COUNTS)')
    # The inherited dispatcher recognizes TAP only for its explicit Node phases.
    source=unique(source,"   if kind in ('overlap_node','admission_node','correction_node','revision_node','universal_successor_node','revision_native_node','ownership_preflight_node'):","   if kind in ('overlap_node','admission_node','correction_node','revision_node','universal_successor_node','revision_native_node','ownership_preflight_node','ownership_release_model'):")
    source=unique(source,"'all_family_native_staging_qualified':False,","'all_family_native_staging_qualified':False,'all_family_first_ownership_native_read_qualified':False,")
    source=unique(source,"  if args.offline_only:raise Blocked('Offline only: PostgreSQL and actual browser site NOT_RUN')","  phase('ownership_release_reference',[sys.executable,'-B','tests/test_recognition_ownership_release_reference.py'])\n  phase('ownership_release_model',[node,'--experimental-strip-types','--test','--test-reporter=tap','tests/recognition-ownership-public-read.test.mjs'])\n  if args.offline_only:raise Blocked('Offline only: PostgreSQL and actual browser site NOT_RUN')")
    source=unique(source,"  result['overall']='PASS_LOCAL_ALL_FAMILY_NATIVE_STAGING';result['native_browser_qualified']=True;code=0","  phase('ownership_native_release_postgres',[sys.executable,'-B','tests/test_recognition_ownership_native_release_postgres.py'])\n  result['all_family_first_ownership_native_read_qualified']=True\n  result['overall']='PASS_LOCAL_ALL_FAMILY_FIRST_OWNERSHIP_NATIVE_READ';result['native_browser_qualified']=True;code=0")
    return source

def main():
    verify();os.umask(0o077)
    with tempfile.TemporaryDirectory(prefix='lts-native-release-base-',dir='/tmp') as tmp:
        root=unpack(Path(tmp));sys.path.insert(0,str(root))
        spec=importlib.util.spec_from_file_location('qualified_native_staging',root/'run_native_staging.py');base=importlib.util.module_from_spec(spec);spec.loader.exec_module(base);base.verify()
        if base.HERE!=root:raise ValueError('Qualified native staging baseline directory identity differs')
        first=base.extend_runner
        def combined(s):return extend_runner(first(s))
        base.extend_runner=combined
        if '--verify-only' not in sys.argv and not any(x=='--output' or x.startswith('--output=') for x in sys.argv[1:]):
            stamp=dt.datetime.now(dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ');sys.argv.extend(['--output',str(HERE/('ownership-native-release-results-'+stamp))])
        rc=base.main()
        if '--verify-only' in sys.argv:
            print(json.dumps({'status':'PASS_NATIVE_RELEASE_RUNNER_INTEGRITY_ONLY','new_phases':NEW,'full_target_tests':416+sum(NEW.values()),'all_family_first_ownership_writer_qualified':False,'all_family_private_ownership_read_qualified':False,'all_family_native_staging_qualified':False,'all_family_first_ownership_native_read_qualified':False,'all_family_revision_publication_qualified':False,'all_family_correction_writer_qualified':False,'e01_atomic_economic_replay_qualified':False,'universal_writer_activation_qualified':False,'earned':False},indent=2))
        return rc

if __name__=='__main__':
    try:sys.exit(main())
    except (OSError,ValueError) as exc:print('BLOCKED:',exc,file=sys.stderr);sys.exit(2)
