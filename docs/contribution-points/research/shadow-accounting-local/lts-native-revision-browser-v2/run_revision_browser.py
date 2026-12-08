#!/usr/bin/env python3
"""Corrected hash-pinned browser extension of the exact 248-test V2 qualification, no Codex."""
from pathlib import Path,PurePosixPath
import datetime as dt,hashlib,importlib.util,json,os,shutil,stat,sys,tempfile,zipfile
HERE=Path(__file__).resolve().parent
BASE='7b89561ebeec8b0fd1d224c8a0363128371f9de8'
BASELINE_SHA='039cdea7cebe183ab94aae3d2f8344224d6cbbc89ee2e992c12ccc03ae929f78'
from revision_browser_stage import COUNTS,unique,sha

def verify():
    m=json.loads((HERE/'package-manifest.json').read_text());
    if m['base_revision']!=BASE:raise ValueError('Frozen base differs')
    for name,want in m['files'].items():
        p=PurePosixPath(name);q=HERE.joinpath(*p.parts)
        if p.is_absolute() or '..' in p.parts or q.is_symlink() or not q.is_file() or not q.resolve().is_relative_to(HERE) or sha(q)!=want:raise ValueError('Package integrity mismatch: '+name)
    files={p.relative_to(HERE).as_posix() for p in (HERE/'additions').rglob('*') if p.is_file() or p.is_symlink()}
    if files!={p for p in m['files'] if p.startswith('additions/')}:raise ValueError('Unexpected revision browser addition membership')
    if sha(HERE/'native-revision-baseline.zip')!=BASELINE_SHA:raise ValueError('Qualified Native Revision V2 baseline changed')
    return len(m['files'])

def unpack(dest):
    seen=set();total=0
    with zipfile.ZipFile(HERE/'native-revision-baseline.zip') as archive:
        for info in archive.infolist():
            p=PurePosixPath(info.filename)
            if p.is_absolute() or '..' in p.parts or not p.parts or p.parts[0]!='lts-native-revision-publication-v2' or stat.S_ISLNK(info.external_attr>>16):raise ValueError('Unsafe nested baseline archive')
            if info.is_dir():continue
            total+=info.file_size
            if info.filename in seen or len(seen)>=256 or total>30*1024*1024:raise ValueError('Nested archive bound exceeded')
            seen.add(info.filename);q=dest.joinpath(*p.parts);q.parent.mkdir(parents=True,exist_ok=True)
            with archive.open(info) as inp,q.open('xb') as out:shutil.copyfileobj(inp,out)
    return (dest/'lts-native-revision-publication-v2').resolve(strict=True)

def extend_runner(source):
    source=unique(source,"  browser_stage.offline(root,PACKAGE,node,env,output,result,original)",f"  browser_stage.offline(root,PACKAGE,node,env,output,result,original)\n  sys.path.insert(0,{str(HERE)!r})\n  import revision_browser_stage\n  revision_browser_stage.offline(root,PACKAGE,node,env,output,result,original)")
    source=unique(source,"  browser_stage.run(root,PACKAGE,scratch,modules,pg,node,env,output,result,original,base)","  browser_stage.run(root,PACKAGE,scratch,modules,pg,node,env,output,result,original,base)\n  revision_browser_stage.run(root,PACKAGE,scratch,modules,pg,node,env,output,result,original,base)")
    source=unique(source,"'phases':{k:{'status':'NOT_RUN'} for k in (*EXPECTED,'browser_control','browser_contract','continuous_browsers')}","'phases':{k:{'status':'NOT_RUN'} for k in (*EXPECTED,'browser_control','browser_contract','continuous_browsers','revision_browser_control','revision_browser_contract','revision_browsers')}")
    source=unique(source,"  result['overall']='PASS_LOCAL_EXPANSION_REVISION_READER';result['native_browser_qualified']=True;code=0","  result['overall']='PASS_LOCAL_EXPANSION_REVISION_BROWSER';result['native_browser_qualified']=True;code=0")
    return source

def main():
    verify();os.umask(0o077)
    with tempfile.TemporaryDirectory(prefix='lts-revision-browser-base-',dir='/tmp') as tmp:
        root=unpack(Path(tmp));spec=importlib.util.spec_from_file_location('qualified_native_revision_v2',root/'run_revision_native.py');base=importlib.util.module_from_spec(spec);spec.loader.exec_module(base);base.verify()
        if base.HERE!=root:raise ValueError('Qualified Native Revision V2 directory identity differs')
        first=base.extend_runner
        def combined(s,base_home):return extend_runner(first(s,base_home))
        base.extend_runner=combined
        if '--verify-only' not in sys.argv and not any(x=='--output' or x.startswith('--output=') for x in sys.argv[1:]):
            stamp=dt.datetime.now(dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ');sys.argv.extend(['--output',str(HERE/('revision-browser-results-'+stamp))])
        rc=base.main()
        if '--verify-only' in sys.argv:print(json.dumps({'status':'PASS_EXTENDED_RUNNER_INTEGRITY_ONLY','new_phases':COUNTS,'full_target_tests':248+sum(COUNTS.values()),'native_revision_browser_qualified':False,'earned':False},indent=2))
        return rc
if __name__=='__main__':
    try:sys.exit(main())
    except (OSError,ValueError) as exc:print('BLOCKED:',exc,file=sys.stderr);sys.exit(2)
