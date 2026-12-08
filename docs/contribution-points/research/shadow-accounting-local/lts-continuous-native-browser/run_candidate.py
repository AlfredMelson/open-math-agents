#!/usr/bin/env python3
"""Re-run the exact qualified V2 and then qualify the continuously changing native site."""
from __future__ import annotations
import argparse, datetime as dt, hashlib, json, os, re, shutil, stat, subprocess, sys, tempfile, zipfile
from pathlib import Path, PurePosixPath
HERE=None
PACKAGE=Path(__file__).resolve().parent
BASE='7b89561ebeec8b0fd1d224c8a0363128371f9de8'
V3_SHA='7f1f76db5d1538fbca249863d32664f1c08054ebf505fccc70ae00feb84dfd34'
MATH_PATH='tests/fixtures/recognition-mathematical-lifecycle.mjs'
MATH_BLOB='9f1333dc35751d4d7d184be0cd8d7867fddd93f5'
BENCH_PATH='scripts/recognition-integration/evidence.mjs'
BENCH_BLOB='62624db428135d0f18d2d055b3a96118deafc744'
EXPECTED={'node':39,'reference':14,'rotation_reference':18,'postgres':5,'rotation_postgres':6,'overlap_node':17,'overlap_reference':8,'overlap_postgres':3}
SQL049_SHA='162eb1e45e9d3297528d7681a2084477e16ab8d3493f17197b20b11d12428844'
class Blocked(RuntimeError):pass

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def checked_path(root,relative):
 p=PurePosixPath(relative)
 if p.is_absolute() or '..' in p.parts or not p.parts:raise Blocked('Unsafe manifest path')
 q=root.joinpath(*p.parts)
 if q.is_symlink() or not q.is_file() or not q.resolve().is_relative_to(root.resolve()):raise Blocked('Missing or unsafe file: '+relative)
 return q

def verify_files(root,manifest):
 for name,digest in manifest['files'].items():
  if sha(checked_path(root,name))!=digest:raise Blocked('Digest mismatch: '+name)

def extract_v3(dest,continuous):
 archive=continuous/'frozen-v3.zip'
 if sha(archive)!=V3_SHA:raise Blocked('Qualified V3 zip differs')
 seen=set();total=0
 with zipfile.ZipFile(archive) as z:
  for info in z.infolist():
   p=PurePosixPath(info.filename);mode=info.external_attr>>16
   if p.is_absolute() or '..' in p.parts or not p.parts or p.parts[0]!='lts-native-integration-v3' or stat.S_ISLNK(mode):raise Blocked('Unsafe frozen V3 archive')
   if info.is_dir():continue
   total+=info.file_size
   if info.filename in seen or len(seen)>=256 or total>30*1024*1024:raise Blocked('V3 archive bound exceeded')
   seen.add(info.filename);q=dest.joinpath(*p.parts);q.parent.mkdir(parents=True,exist_ok=True)
   with z.open(info) as inp,q.open('xb') as out:shutil.copyfileobj(inp,out)
 root=dest/'lts-native-integration-v3';m=json.loads((root/'package-manifest.json').read_text())
 if m['base_revision']!=BASE:raise Blocked('V3 base mismatch')
 verify_files(root,m);return root,len(m['files'])

def unpack_continuous(dest):
 archive=HERE/'continuous-v3.zip'
 if sha(archive)!='1901ead2ff7982b51d23c358f48088092e0da0a6bae5d73d1b9269dc79b5b96f':raise Blocked('Qualified Continuous V3 archive differs')
 seen=set();total=0
 with zipfile.ZipFile(archive) as z:
  for info in z.infolist():
   name=PurePosixPath(info.filename)
   if name.is_absolute() or '..' in name.parts or not name.parts or name.parts[0]!='lts-continuous-recognition-v3' or stat.S_ISLNK(info.external_attr>>16):raise Blocked('Unsafe continuous archive')
   if info.is_dir():continue
   total+=info.file_size
   if info.filename in seen or len(seen)>=256 or total>30*1024*1024:raise Blocked('Continuous archive bound exceeded')
   seen.add(info.filename);q=dest.joinpath(*name.parts);q.parent.mkdir(parents=True,exist_ok=True)
   with z.open(info) as inp,q.open('xb') as out:shutil.copyfileobj(inp,out)
 root=dest/'lts-continuous-recognition-v3';m=json.loads((root/'package-manifest.json').read_text())
 if m['base_revision']!=BASE:raise Blocked('Continuous base differs')
 verify_files(root,m);return root

def main(baseline):
 global HERE
 HERE=Path(baseline).resolve();sys.path.insert(0,str(HERE))
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--repo',default='.');p.add_argument('--pg-bin');p.add_argument('--output',type=Path);p.add_argument('--offline-only',action='store_true');p.add_argument('--modules');p.add_argument('--playwright-module');args=p.parse_args()
 stamp=dt.datetime.now(dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ');output=(args.output or PACKAGE/('continuous-native-results-'+stamp)).expanduser().resolve();output.mkdir(mode=0o700,parents=True,exist_ok=False)
 result={'base_revision':BASE,'baseline_v3_sha256':V3_SHA,'overall':'BLOCKED','earned':False,'production_qualified':False,'legacy_concurrent_qualified':False,'cut_rotation_qualified':False,'rotation_scope':'overlapping_original_expansion_successors_only','cross_cut_priority_reference_only':True,'native_browser_qualified':False,'native_reader_qualified':False,'uninterrupted_rotation_qualified':False,'native_marginal_qualified':False,'phases':{k:{'status':'NOT_RUN'} for k in (*EXPECTED,'browser_control','browser_contract','continuous_browsers')}};code=2;pg=None;scratch=None;base=None;preserve=False
 try:
  if sys.version_info<(3,11):raise Blocked('Python 3.11+ required')
  manifest=json.loads((HERE/'package-manifest.json').read_text());verify_files(HERE,manifest)
  if manifest['base_revision']!=BASE:raise Blocked('Base revision differs')
  scratch=Path(tempfile.mkdtemp(prefix='lts-u-',dir='/tmp')).resolve();(scratch/'pg').mkdir(mode=0o700)
  continuous=unpack_continuous(scratch);v3,n=extract_v3(scratch,continuous);result['v3_manifest_files_verified']=n
  sys.path.insert(0,str(v3));import base_qualification as base;import prepare_native as native;import run_native as original
  env=base.clean_env();node=shutil.which('node',path=env.get('PATH'))
  if not node:raise Blocked('Existing Node 22 required')
  result['node_version']=base.invoke([node,'--version'],env=env)
  if not result['node_version'].startswith('v22.'):raise Blocked('Existing Node 22 required')
  base.invoke([node,'-e','require("node:sqlite")'],env=env)
  if not args.offline_only:
   if sys.platform!='darwin' or not Path('/usr/bin/sandbox-exec').exists():raise Blocked('Complete native browser run requires the existing macOS isolated launcher')
   pg,result['postgres_version']=base.find_pg16(args.pg_bin,env)
   modules=original.modules_at(Path(args.repo).expanduser().resolve(),args.modules)
   playwright=args.playwright_module or os.environ.get('PLAYWRIGHT_MODULE')
   if playwright:
    entry=Path(playwright).expanduser().resolve()
    if not entry.is_file():raise Blocked('Existing Playwright module entry point not found')
    env['PLAYWRIGHT_MODULE']=str(entry)
   elif not (modules/'playwright/package.json').is_file():raise Blocked('Existing Playwright module required; no downloads')
  base.ARCHIVE_PATHS=original.ARCHIVE;base.PINNED.update(native.PINS);base.PINNED.update({MATH_PATH:MATH_BLOB,BENCH_PATH:BENCH_BLOB})
  root,stats=base.archive_frozen(Path(args.repo).expanduser().resolve(),scratch,v3/base.PATCH_NAME,env);result['source_archive']=stats
  native.prepare(root)
  result['sql_046_sha256']=base.sha256(root/'supabase/pending-review/046_recognition_expansion_journal_shadow.sql')
  if result['sql_046_sha256']!=native.SQL046:raise Blocked('Qualified 046 changed')
  fixture=root/MATH_PATH
  if base.blob_hash(fixture.read_bytes())!=MATH_BLOB:raise Blocked('Math fixture differs')
  fixture.write_text(native.replace(fixture.read_text(),'      actorIds: actors, ...(native && { records }),','      actorIds: actors, sourceObservations: primary.map(row => ({workId:row.evidence.accounting.body.workId, outcome:row.evidence.outcome.body})), ...(native && { records }),'))
  for source in (continuous/'additions',HERE/'additions'):
   for src in sorted(source.rglob('*')):
    if src.is_file():
     q=root/src.relative_to(source);q.parent.mkdir(parents=True,exist_ok=True)
     if q.exists():raise Blocked('Unexpected existing addition: '+str(q))
     shutil.copyfile(src,q)
  import prepare_overlap_native
  prepare_overlap_native.prepare(root)
  result['sql_050_sha256']=sha(root/'supabase/pending-review/050_recognition_rotating_cut_shadow.sql')
  if result['sql_050_sha256']!=sha(continuous/'additions/supabase/pending-review/050_recognition_rotating_cut_shadow.sql'):raise Blocked('Qualified 050 changed')
  if sha(root/'supabase/pending-review/049_recognition_unified_cut_shadow.sql')!=SQL049_SHA:raise Blocked('Qualified Unified V3 migration changed')
  base.EXPECTED.update(EXPECTED)
  original_parse=base.parse_counts
  def parse_counts(kind,text,code):
   if kind=='overlap_node':
    previous=base.EXPECTED['node'];base.EXPECTED['node']=EXPECTED[kind]
    try:return original_parse('node',text,code)
    finally:base.EXPECTED['node']=previous
   return original_parse(kind,text,code)
  base.parse_counts=parse_counts
  def phase(k,argv):
   r=base.run_phase(k,argv,root,env,output);result['phases'][k]=r
   if r['status']!='PASS':raise RuntimeError(k+' qualification failed; inspect '+r['log'])
  phase('node',[node,'--test','tests/recognition-unified-cut.test.mjs','tests/recognition-marginal-journal.test.mjs','tests/recognition-priority-continuity.test.mjs'])
  phase('reference',[sys.executable,'-B','tests/test_recognition_unified_reference.py'])
  phase('rotation_reference',[sys.executable,'-B','tests/test_recognition_rotating_reference.py'])
  phase('overlap_node',[node,'--experimental-strip-types','--test','tests/recognition-overlap-priority.test.mjs','tests/recognition-marginal-public-read.test.mjs'])
  phase('overlap_reference',[sys.executable,'-B','tests/test_recognition_overlap_reference.py'])
  # These harness tests use only the verified original fixture and the new
  # controller; the V2 database assertions run without observers first.
  import browser_stage
  browser_stage.offline(root,PACKAGE,node,env,output,result,original)
  if args.offline_only:raise Blocked('Offline only: PostgreSQL and actual browser site NOT_RUN')
  pg,result['postgres_version']=base.find_pg16(args.pg_bin,env)
  if os.getuid()==0:raise Blocked('Normal non-root local account required')
  env['CPV1_PG_BINDIR']=str(pg);env['LTS_EXPANSION_PG_SCRATCH']=str(scratch/'pg')
  phase('postgres',[sys.executable,'-B','tests/test_recognition_unified_postgres.py'])
  phase('rotation_postgres',[sys.executable,'-B','tests/test_recognition_rotating_postgres.py'])
  phase('overlap_postgres',[sys.executable,'-B','tests/test_recognition_overlap_postgres.py'])
  result['cut_rotation_qualified']=True;result['uninterrupted_rotation_qualified']=True;result['cross_cut_priority_reference_only']=False;result['native_marginal_qualified']=True;result['native_reader_qualified']=True
  browser_stage.run(root,PACKAGE,scratch,modules,pg,node,env,output,result,original,base)
  result['overall']='PASS_LOCAL_CONTINUOUS_NATIVE';result['native_browser_qualified']=True;code=0
 except (Blocked,) as exc:result['reason']=str(exc)
 except KeyboardInterrupt:result['overall']='INTERRUPTED';code=1
 except Exception as exc:
  if base is not None and isinstance(exc,base.Blocked):result['reason']=str(exc)
  else:result['overall']='FAIL';result['reason']=f'{type(exc).__name__}: {exc}';code=1
 finally:
  if result.get('browser_cleanup_warning'):preserve=True
  if scratch and pg:
   for marker in (scratch/'pg').rglob('postmaster.pid'):
    data=marker.parent
    if data.is_symlink() or not data.resolve().is_relative_to((scratch/'pg').resolve()):preserve=True;continue
    try:base.invoke([pg/'pg_ctl','-D',data,'-m','immediate','-w','stop'],env=env,timeout=30)
    except Exception:preserve=True
  if scratch:
   if preserve:result['private_scratch_to_inspect']=str(scratch);result['overall']='FAIL';code=1
   else:shutil.rmtree(scratch)
  result['finished_utc']=dt.datetime.now(dt.timezone.utc).isoformat();(output/'result.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
  print(json.dumps(result,indent=2,sort_keys=True));print('Evidence directory:',output)
 return code

