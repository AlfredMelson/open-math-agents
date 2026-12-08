#!/usr/bin/env python3
"""Extend exact Complete Accounting baseline with revision-publication tests.
No universal activation, legacy production writer, or real points are enabled.
"""
from pathlib import Path, PurePosixPath
import datetime as dt
import hashlib, importlib.util, json, os, shutil, stat, sys, tempfile, zipfile
HERE=Path(__file__).resolve().parent
BASE='7b89561ebeec8b0fd1d224c8a0363128371f9de8'
BASELINE_SHA='2b6cae85781325b77985003bf6202fa7beeded4e996a7fc3e67528daceecf4cb'
NEW={'revision_native_node':13,'revision_native_reference':9,'revision_native_postgres':2}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def verify():
    m=json.loads((HERE/'package-manifest.json').read_text())
    if m['base_revision']!=BASE:raise ValueError('Frozen base differs')
    for name,want in m['files'].items():
        p=PurePosixPath(name);q=HERE.joinpath(*p.parts)
        if p.is_absolute() or '..' in p.parts or q.is_symlink() or not q.is_file() or not q.resolve().is_relative_to(HERE) or sha(q)!=want:raise ValueError('Package integrity mismatch: '+name)
    files={p.relative_to(HERE).as_posix() for p in (HERE/'additions').rglob('*') if p.is_file() or p.is_symlink()}
    if files!={p for p in m['files'] if p.startswith('additions/')}:raise ValueError('Unexpected revision publication addition membership')
    if sha(HERE/'complete-accounting-baseline.zip')!=BASELINE_SHA:raise ValueError('Qualified Complete Accounting baseline changed')
    return len(m['files'])
def unpack(dest):
    seen=set();total=0
    with zipfile.ZipFile(HERE/'complete-accounting-baseline.zip') as archive:
        for info in archive.infolist():
            p=PurePosixPath(info.filename)
            if p.is_absolute() or '..' in p.parts or not p.parts or p.parts[0]!='lts-complete-accounting' or stat.S_ISLNK(info.external_attr>>16):raise ValueError('Unsafe nested baseline archive')
            if info.is_dir():continue
            total+=info.file_size
            if info.filename in seen or len(seen)>=256 or total>30*1024*1024:raise ValueError('Nested archive bound exceeded')
            seen.add(info.filename);q=dest.joinpath(*p.parts);q.parent.mkdir(parents=True,exist_ok=True)
            with archive.open(info) as inp,q.open('xb') as out:shutil.copyfileobj(inp,out)
    return dest/'lts-complete-accounting'
def replace(source,old,new):
    if source.count(old)!=1:raise ValueError('Qualified runner anchor differs: '+old[:100])
    return source.replace(old,new)
def extend_runner(source,base_home):
    # Complete Accounting constructs its anchor from Path(__file__).resolve().
    # Use that same canonical directory identity: macOS /tmp -> /private/tmp.
    base_home=Path(base_home).resolve(strict=True)
    anchor=f"  for source in (continuous/'additions',HERE/'additions',EXTRA_PACKAGE/'additions',Path({str(base_home)!r})/'additions'):"
    replacement=anchor[:-2]+f",Path({str(HERE)!r})/'additions'):"
    source=replace(source,anchor,replacement)
    source=replace(source,'  EXPECTED.update(EXTRA_COUNTS)',f'  EXTRA_COUNTS.update({NEW!r})\n  EXPECTED.update(EXTRA_COUNTS)')
    source=replace(source,"   if kind in ('overlap_node','admission_node','correction_node','revision_node','universal_successor_node'):","   if kind in ('overlap_node','admission_node','correction_node','revision_node','universal_successor_node','revision_native_node'):")
    source=replace(source,"  root,stats=base.archive_frozen(","  base.PINNED.update({\'supabase/pending-review/036_recognition_public_record_read_shadow.sql\':\'802f465a38b03915307e434cba47b347ebbaa85d\',\'app/contributions/[workId]/page.tsx\':\'e4af9e36ee87631c8c5742ba3c676b3f05aa4282\'})\n  root,stats=base.archive_frozen(")
    source=replace(source,"  prepare_overlap_native.prepare(root)",f"  prepare_overlap_native.prepare(root)\n  sys.path.insert(0,{str(HERE)!r})\n  import prepare_revision_native\n  prepare_revision_native.prepare(root)")
    source=replace(source,"  if args.offline_only:raise Blocked('Offline only: PostgreSQL and actual browser site NOT_RUN')","  phase('revision_native_node',[node,'--experimental-strip-types','--test','tests/recognition-revision-public-read.test.mjs'])\n  phase('revision_native_reference',[sys.executable,'-B','tests/test_recognition_revision_publication_reference.py'])\n  if args.offline_only:raise Blocked('Offline only: PostgreSQL and actual browser site NOT_RUN')")
    source=replace(source,"  result['expansion_revision_chain_qualified']=True","  result['expansion_revision_chain_qualified']=True\n  phase('revision_native_postgres',[sys.executable,'-B','tests/test_recognition_revision_publication_postgres.py'])\n  result['native_revision_publication_qualified']=True")
    source=replace(source,"  result['overall']='PASS_LOCAL_EXPANSION_CORRECTION_CHAIN';result['native_browser_qualified']=True;code=0","  result['overall']='PASS_LOCAL_EXPANSION_REVISION_READER';result['native_browser_qualified']=True;code=0")
    source=replace(source,"'native_revision_publication_qualified':False,","'native_revision_publication_qualified':False,'native_revision_browser_qualified':False,'universal_writer_activation_qualified':False,")
    return source

def main():
    count=verify();os.umask(0o077)
    with tempfile.TemporaryDirectory(prefix='lts-revision-publication-base-',dir='/tmp') as tmp:
        root=unpack(Path(tmp)).resolve(strict=True);spec=importlib.util.spec_from_file_location('qualified_complete_accounting',root/'run_accounting.py');base=importlib.util.module_from_spec(spec);spec.loader.exec_module(base);base.verify();first=base.extend_runner
        if base.HERE!=root:raise ValueError('Qualified Complete Accounting directory identity differs')
        def combined(s):return extend_runner(first(s),root)
        base.extend_runner=combined
        if '--verify-only' in sys.argv:
            if len(sys.argv)!=2:raise ValueError('--verify-only takes no other arguments')
            functional=base.unpack(Path(tmp)/'functional');spec2=importlib.util.spec_from_file_location('nested_functional_v2',functional/'run_functional.py');previous=importlib.util.module_from_spec(spec2);spec2.loader.exec_module(previous);previous.verify()
            with zipfile.ZipFile(functional/'continuous-native-baseline.zip') as z:source=z.read('lts-continuous-native-browser/run_candidate.py').decode('utf-8')
            compile(combined(previous.extend_runner(source)),'extended-runner','exec')
            print(json.dumps({'status':'PASS_PACKAGE_INTEGRITY_ONLY','files_verified':count,'baseline_sha256':BASELINE_SHA,'base_revision':BASE,'new_phases':NEW,'database_qualified':False,'universal_writer_activation_qualified':False,'earned':False},indent=2));return 0
        if not any(x=='--output' or x.startswith('--output=') for x in sys.argv[1:]):
            stamp=dt.datetime.now(dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ');sys.argv.extend(['--output',str(HERE/('revision-native-results-'+stamp))])
        return base.main()
if __name__=='__main__':
    try:sys.exit(main())
    except (OSError,ValueError) as exc:print('BLOCKED:',exc,file=sys.stderr);sys.exit(2)
