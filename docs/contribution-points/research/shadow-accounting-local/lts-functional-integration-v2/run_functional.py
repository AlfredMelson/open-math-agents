#!/usr/bin/env python3
"""Run unchanged continuous-native qualification plus protected-legacy additions.
Only scratch files are changed. This does not qualify deployed Solution Points.
"""
from pathlib import Path, PurePosixPath
import datetime as dt
import hashlib, importlib.util, json, os, shutil, stat, sys, tempfile, types, zipfile
HERE=Path(__file__).resolve().parent
BASE='7b89561ebeec8b0fd1d224c8a0363128371f9de8'
BASELINE_SHA='f8d661dcf5c1ef13761b010010800475bb4e2894afc9204b054abea0bab8bdda'
NEW={'legacy_reference':15,'admission_node':16,'correction_node':10,'legacy_postgres':6}

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def verify():
    m=json.loads((HERE/'package-manifest.json').read_text())
    if m['base_revision']!=BASE:raise ValueError('Frozen base differs')
    for name,want in m['files'].items():
        p=PurePosixPath(name);q=HERE.joinpath(*p.parts)
        if p.is_absolute() or '..' in p.parts or q.is_symlink() or not q.is_file() or not q.resolve().is_relative_to(HERE) or sha(q)!=want:raise ValueError('Package integrity mismatch: '+name)
    files={p.relative_to(HERE).as_posix() for p in (HERE/'additions').rglob('*') if p.is_file() or p.is_symlink()}
    if files!={p for p in m['files'] if p.startswith('additions/')}:raise ValueError('Unexpected compatibility addition membership')
    if sha(HERE/'continuous-native-baseline.zip')!=BASELINE_SHA:raise ValueError('Qualified continuous-native baseline changed')
    return len(m['files'])

def unpack(dest):
    seen=set();total=0
    with zipfile.ZipFile(HERE/'continuous-native-baseline.zip') as archive:
        for info in archive.infolist():
            p=PurePosixPath(info.filename)
            if p.is_absolute() or '..' in p.parts or not p.parts or p.parts[0]!='lts-continuous-native-browser' or stat.S_ISLNK(info.external_attr>>16):raise ValueError('Unsafe nested baseline archive')
            if info.is_dir():continue
            total+=info.file_size
            if info.filename in seen or len(seen)>=256 or total>30*1024*1024:raise ValueError('Nested archive bound exceeded')
            seen.add(info.filename);q=dest.joinpath(*p.parts);q.parent.mkdir(parents=True,exist_ok=True)
            with archive.open(info) as inp,q.open('xb') as out:shutil.copyfileobj(inp,out)
    return dest/'lts-continuous-native-browser'

def unique(source,old,new):
    if source.count(old)!=1:raise ValueError('Qualified runner anchor differs: '+old[:100])
    return source.replace(old,new)

def extend_runner(source):
    # The source came from the exact hash-verified immutable baseline. Extend
    # its actual phase pipeline in memory. All inherited test calls remain.
    source=unique(source,"  for source in (continuous/'additions',HERE/'additions'):","  for source in (continuous/'additions',HERE/'additions',EXTRA_PACKAGE/'additions'):")
    source=unique(source,'  base.EXPECTED.update(EXPECTED)','  EXPECTED.update(EXTRA_COUNTS)\n  base.EXPECTED.update(EXPECTED)\n  result[\'phases\'].update({k:{\'status\':\'NOT_RUN\'} for k in EXTRA_COUNTS})\n  result.update(protected_legacy_shadow_qualified=False,production_submission_adapters_qualified=False,amount_and_reversal_journal_qualified=False,unrestricted_cross_family_rotation_qualified=False,legacy_bridge_sql_sha256=sha(root/\'supabase/pending-review/053_recognition_protected_legacy_shadow.sql\'))')
    source=unique(source,"   if kind=='overlap_node':","   if kind in ('overlap_node','admission_node','correction_node'):")
    source=unique(source,"  if args.offline_only:raise Blocked('Offline only: PostgreSQL and actual browser site NOT_RUN')","  phase('legacy_reference',[sys.executable,'-B','tests/test_recognition_legacy_bridge_reference.py'])\n  phase('admission_node',[node,'--test','tests/recognition-admission-adapters.test.mjs'])\n  phase('correction_node',[node,'--test','tests/recognition-correction-reference.test.mjs'])\n  if args.offline_only:raise Blocked('Offline only: PostgreSQL and actual browser site NOT_RUN')")
    source=unique(source,"  phase('overlap_postgres',[sys.executable,'-B','tests/test_recognition_overlap_postgres.py'])","  phase('overlap_postgres',[sys.executable,'-B','tests/test_recognition_overlap_postgres.py'])\n  phase('legacy_postgres',[sys.executable,'-B','tests/test_recognition_legacy_bridge_postgres.py'])\n  result['protected_legacy_shadow_qualified']=True")
    source=unique(source,"  result['overall']='PASS_LOCAL_CONTINUOUS_NATIVE';result['native_browser_qualified']=True;code=0","  result['overall']='PASS_LOCAL_PROTECTED_LEGACY_COMPATIBILITY';result['native_browser_qualified']=True;code=0")
    # New flags must also exist if blocked before archive/runtime preparation.
    source=unique(source,"'legacy_concurrent_qualified':False,","'legacy_concurrent_qualified':False,'protected_legacy_shadow_qualified':False,'production_submission_adapters_qualified':False,'amount_and_reversal_journal_qualified':False,'unrestricted_cross_family_rotation_qualified':False,")
    return source

def load_module(name,path):
    spec=importlib.util.spec_from_file_location(name,path);module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module

def main():
    count=verify();os.umask(0o077)
    with tempfile.TemporaryDirectory(prefix='lts-functional-base-',dir='/tmp') as tmp:
        scratch=Path(tmp);baseline=unpack(scratch);sys.path.insert(0,str(baseline))
        entry=load_module('qualified_continuous_entry',baseline/'run_continuous_native.py');entry.verify()
        original=baseline/'run_candidate.py';source=extend_runner(original.read_text())
        code=compile(source,str(original),'exec')
        nested=entry.unpack(scratch)
        if '--verify-only' in sys.argv:
            if len(sys.argv)!=2:raise ValueError('--verify-only takes no other arguments')
            print(json.dumps({'status':'PASS_PACKAGE_INTEGRITY_ONLY','files_verified':count,'baseline_sha256':BASELINE_SHA,'base_revision':BASE,'new_phases':NEW,'database_qualified':False,'earned':False},indent=2));return 0
        if not any(x=='--output' or x.startswith('--output=') for x in sys.argv[1:]):
            stamp=dt.datetime.now(dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ');sys.argv.extend(['--output',str(HERE/('functional-results-'+stamp))])
        module=types.ModuleType('extended_qualified_runner');module.__file__=str(original);module.EXTRA_PACKAGE=HERE;module.EXTRA_COUNTS=NEW;sys.modules[module.__name__]=module;exec(code,module.__dict__)
        return module.main(nested)
if __name__=='__main__':
    try:sys.exit(main())
    except (OSError,ValueError) as exc:print('BLOCKED:',exc,file=sys.stderr);sys.exit(2)
