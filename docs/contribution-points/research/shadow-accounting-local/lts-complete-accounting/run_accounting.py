#!/usr/bin/env python3
"""Extend exact Functional V2; private shadow only, no production or issuance."""
from pathlib import Path, PurePosixPath
import datetime as dt
import hashlib, importlib.util, json, os, shutil, stat, sys, tempfile, zipfile
HERE=Path(__file__).resolve().parent
BASE='7b89561ebeec8b0fd1d224c8a0363128371f9de8'
BASELINE_SHA='7956ed4306af37d0143578f9877c675de9bc6ea695ab2cccad5049abb9c1a92b'
NEW={'revision_node':10,'universal_successor_node':10,'revision_reference':10,'revision_postgres':5}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def verify():
    m=json.loads((HERE/'package-manifest.json').read_text())
    if m['base_revision']!=BASE:raise ValueError('Frozen base differs')
    for name,want in m['files'].items():
        p=PurePosixPath(name);q=HERE.joinpath(*p.parts)
        if p.is_absolute() or '..' in p.parts or q.is_symlink() or not q.is_file() or not q.resolve().is_relative_to(HERE) or sha(q)!=want:raise ValueError('Package integrity mismatch: '+name)
    files={p.relative_to(HERE).as_posix() for p in (HERE/'additions').rglob('*') if p.is_file() or p.is_symlink()}
    if files!={p for p in m['files'] if p.startswith('additions/')}:raise ValueError('Unexpected accounting addition membership')
    if sha(HERE/'functional-v2-baseline.zip')!=BASELINE_SHA:raise ValueError('Qualified Functional V2 baseline changed')
    return len(m['files'])
def unpack(dest):
    seen=set();total=0
    with zipfile.ZipFile(HERE/'functional-v2-baseline.zip') as archive:
        for info in archive.infolist():
            p=PurePosixPath(info.filename)
            if p.is_absolute() or '..' in p.parts or not p.parts or p.parts[0]!='lts-functional-integration-v2' or stat.S_ISLNK(info.external_attr>>16):raise ValueError('Unsafe nested baseline archive')
            if info.is_dir():continue
            total+=info.file_size
            if info.filename in seen or len(seen)>=256 or total>30*1024*1024:raise ValueError('Nested archive bound exceeded')
            seen.add(info.filename);q=dest.joinpath(*p.parts);q.parent.mkdir(parents=True,exist_ok=True)
            with archive.open(info) as inp,q.open('xb') as out:shutil.copyfileobj(inp,out)
    return dest/'lts-functional-integration-v2'
def replace(source,old,new):
    if source.count(old)!=1:raise ValueError('Qualified runner anchor differs: '+old[:100])
    return source.replace(old,new)
def extend_runner(source):
    source=replace(source,"  for source in (continuous/'additions',HERE/'additions',EXTRA_PACKAGE/'additions'):",f"  for source in (continuous/'additions',HERE/'additions',EXTRA_PACKAGE/'additions',Path({str(HERE)!r})/'additions'):")
    source=replace(source,'  EXPECTED.update(EXTRA_COUNTS)',f'  EXTRA_COUNTS.update({NEW!r})\n  EXPECTED.update(EXTRA_COUNTS)')
    source=replace(source,"   if kind in ('overlap_node','admission_node','correction_node'):","   if kind in ('overlap_node','admission_node','correction_node','revision_node','universal_successor_node'):")
    source=replace(source,"'legacy_concurrent_qualified':False,","'legacy_concurrent_qualified':False,'expansion_revision_chain_qualified':False,'universal_successor_reference_qualified':False,'native_revision_publication_qualified':False,'all_family_revision_qualified':False,")
    source=replace(source,"  if args.offline_only:raise Blocked('Offline only: PostgreSQL and actual browser site NOT_RUN')","  phase('revision_node',[node,'--test','tests/recognition-revision-chain.test.mjs'])\n  phase('universal_successor_node',[node,'--test','tests/recognition-universal-successor.test.mjs'])\n  result['universal_successor_reference_qualified']=True\n  phase('revision_reference',[sys.executable,'-B','tests/test_recognition_revision_reference.py'])\n  if args.offline_only:raise Blocked('Offline only: PostgreSQL and actual browser site NOT_RUN')")
    source=replace(source,"  result['protected_legacy_shadow_qualified']=True","  result['protected_legacy_shadow_qualified']=True\n  phase('revision_postgres',[sys.executable,'-B','tests/test_recognition_revision_postgres.py'])\n  result['expansion_revision_chain_qualified']=True")
    source=replace(source,"  result['overall']='PASS_LOCAL_PROTECTED_LEGACY_COMPATIBILITY';result['native_browser_qualified']=True;code=0","  result['overall']='PASS_LOCAL_EXPANSION_CORRECTION_CHAIN';result['native_browser_qualified']=True;code=0")
    return source

def main():
    count=verify();os.umask(0o077)
    with tempfile.TemporaryDirectory(prefix='lts-accounting-base-',dir='/tmp') as tmp:
        root=unpack(Path(tmp));spec=importlib.util.spec_from_file_location('qualified_functional_v2',root/'run_functional.py');base=importlib.util.module_from_spec(spec);spec.loader.exec_module(base);base.verify();first=base.extend_runner
        def combined(s):return extend_runner(first(s))
        base.extend_runner=combined
        if '--verify-only' in sys.argv:
            if len(sys.argv)!=2:raise ValueError('--verify-only takes no other arguments')
            # Compile the exact nested pipeline, without starting it or fetching anything.
            with zipfile.ZipFile(root/'continuous-native-baseline.zip') as z:source=z.read('lts-continuous-native-browser/run_candidate.py').decode('utf-8')
            compile(combined(source),'extended-runner','exec')
            print(json.dumps({'status':'PASS_PACKAGE_INTEGRITY_ONLY','files_verified':count,'baseline_sha256':BASELINE_SHA,'base_revision':BASE,'new_phases':NEW,'database_qualified':False,'earned':False},indent=2));return 0
        if not any(x=='--output' or x.startswith('--output=') for x in sys.argv[1:]):
            stamp=dt.datetime.now(dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ');sys.argv.extend(['--output',str(HERE/('accounting-results-'+stamp))])
        return base.main()
if __name__=='__main__':
    try:sys.exit(main())
    except (OSError,ValueError) as exc:print('BLOCKED:',exc,file=sys.stderr);sys.exit(2)
