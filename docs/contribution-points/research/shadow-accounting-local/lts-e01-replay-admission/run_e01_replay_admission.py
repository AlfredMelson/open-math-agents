#!/usr/bin/env python3
"""Extend exact 494-test browser baseline with nonposting E01 scope admission."""
from pathlib import Path,PurePosixPath
import datetime as dt,hashlib,importlib.util,json,os,shutil,stat,sys,tempfile,zipfile
HERE=Path(__file__).resolve().parent
BASE='7b89561ebeec8b0fd1d224c8a0363128371f9de8'
BASELINE_SHA='fe2defb435bb94498534ff0ab2f1a751eccaf331fe42627d0de325028c1b4f2c'
NEW={'e01_replay_attestations':18,'e01_replay_reference':31,'e01_replay_postgres':1}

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
    if files!={p for p in m['files'] if p.startswith('additions/')}:raise ValueError('Unexpected E01 replay addition membership')
    if sha(HERE/'ownership-browser-baseline.zip')!=BASELINE_SHA:raise ValueError('Qualified 494-test ownership browser archive changed')
    return len(m['files'])

def unpack(dest):
    seen=set();total=0
    with zipfile.ZipFile(HERE/'ownership-browser-baseline.zip') as archive:
        for info in archive.infolist():
            p=PurePosixPath(info.filename)
            if p.is_absolute() or '..' in p.parts or not p.parts or p.parts[0]!='lts-all-family-ownership-browser' or stat.S_ISLNK(info.external_attr>>16):raise ValueError('Unsafe nested baseline archive')
            if info.is_dir():continue
            total+=info.file_size
            if info.filename in seen or len(seen)>=256 or total>30*1024*1024:raise ValueError('Nested archive bound exceeded')
            seen.add(info.filename);q=dest.joinpath(*p.parts);q.parent.mkdir(parents=True,exist_ok=True)
            with archive.open(info) as inp,q.open('xb') as out:shutil.copyfileobj(inp,out)
    return (dest/'lts-all-family-ownership-browser').resolve(strict=True)

def extend_runner(source):
    source=unique(source,'  import prepare_overlap_native',f"  for source in (Path({str(HERE)!r})/'additions',):\n   for src in sorted(source.rglob('*')):\n    if src.is_file():\n     q=root/src.relative_to(source);q.parent.mkdir(parents=True,exist_ok=True)\n     if q.exists() or q.is_symlink():raise Blocked('Unexpected existing E01 replay addition: '+str(q))\n     shutil.copyfile(src,q)\n  import prepare_overlap_native")
    source=unique(source,'  EXPECTED.update(EXTRA_COUNTS)',f'  EXTRA_COUNTS.update({NEW!r})\n  EXPECTED.update(EXTRA_COUNTS)')
    source=unique(source,"'ownership_release_model','ownership_browser_contract'):","'ownership_release_model','ownership_browser_contract','e01_replay_attestations'):")
    source=unique(source,"'all_family_first_ownership_browser_qualified':False,","'all_family_first_ownership_browser_qualified':False,'e01_replay_admission_qualified':False,")
    source=unique(source,"  if args.offline_only:raise Blocked('Offline only: PostgreSQL and actual browser site NOT_RUN')","  phase('e01_replay_reference',[sys.executable,'-B','tests/test_recognition_e01_replay_reference.py'])\n  phase('e01_replay_attestations',[node,'--test','--test-reporter=tap','tests/recognition-e01-replay-attestations.test.mjs'])\n  if args.offline_only:raise Blocked('Offline only: PostgreSQL and actual browser site NOT_RUN')")
    source=unique(source,"  ownership_browser_stage.run(root,PACKAGE,scratch,modules,pg,node,env,output,result,original,base)","  phase('e01_replay_postgres',[sys.executable,'-B','tests/test_recognition_e01_replay_postgres.py'])\n  result['e01_replay_admission_qualified']=True\n  ownership_browser_stage.run(root,PACKAGE,scratch,modules,pg,node,env,output,result,original,base)")
    source=unique(source,"  result['overall']='PASS_LOCAL_ALL_FAMILY_FIRST_OWNERSHIP_NATIVE_BROWSER';result['native_browser_qualified']=True;code=0","  result['overall']='PASS_LOCAL_E01_REPLAY_ADMISSION_NONPOSTING';result['native_browser_qualified']=True;code=0")
    return source

def main():
    verify();os.umask(0o077)
    with tempfile.TemporaryDirectory(prefix='lts-e01-replay-base-',dir='/tmp') as tmp:
        root=unpack(Path(tmp));sys.path.insert(0,str(root))
        spec=importlib.util.spec_from_file_location('qualified_ownership_browser',root/'run_ownership_browser.py');base=importlib.util.module_from_spec(spec);spec.loader.exec_module(base);base.verify()
        if base.HERE!=root:raise ValueError('Qualified ownership browser baseline directory identity differs')
        first=base.extend_runner
        def combined(s):return extend_runner(first(s))
        base.extend_runner=combined
        if '--verify-only' not in sys.argv and not any(x=='--output' or x.startswith('--output=') for x in sys.argv[1:]):
            stamp=dt.datetime.now(dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ');sys.argv.extend(['--output',str(HERE/('e01-replay-admission-results-'+stamp))])
        rc=base.main()
        if '--verify-only' in sys.argv:
            print(json.dumps({'status':'PASS_E01_REPLAY_ADMISSION_RUNNER_INTEGRITY_ONLY','new_phases':NEW,'full_target_tests':494+sum(NEW.values()),'e01_replay_admission_qualified':False,'all_family_first_ownership_browser_qualified':False,'e01_atomic_economic_replay_qualified':False,'all_family_correction_writer_qualified':False,'all_family_revision_publication_qualified':False,'universal_writer_activation_qualified':False,'earned':False,'postingAuthorized':False},indent=2))
        return rc

if __name__=='__main__':
    try:sys.exit(main())
    except (OSError,ValueError) as exc:print('BLOCKED:',exc,file=sys.stderr);sys.exit(2)
