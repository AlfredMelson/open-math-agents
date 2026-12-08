#!/usr/bin/env python3
"""Frozen LTS native integration candidate: disposable local qualification only."""
from __future__ import annotations
import argparse, datetime as dt, json, os, re, shutil, signal, socket, subprocess, sys, tempfile, time
from pathlib import Path
import base_qualification as base
import prepare_native as native
from publisher_control import PublisherControl
HERE=Path(__file__).resolve().parent
ARCHIVE=('app','components','lib','scripts','types','worker','public','content','supabase/pending-review',
 'tools/prooflen.py','package.json','package-lock.json','tsconfig.json','vite.config.ts','next.config.mjs','cloudflare.config.ts',
 'tests/certificate-fixture.mjs','tests/fixtures/recognition-mathematical-cases.mjs','tests/fixtures/recognition-mathematical-lifecycle.mjs',
 'tests/recognition-native-read.test.mjs')
PHASES={'node':243,'reference':21,'native_read':72,'submission_priority':30,'mixed_reference':11,'frozen_native_read':None,'postgres':12,'mixed_postgres':1,'native_browsers':4}

def stop(proc):
 if proc.poll() is not None:return
 # The frozen launcher's TERM handler cleans its own private services.
 proc.terminate()
 try:proc.wait(timeout=45)
 except subprocess.TimeoutExpired:
  os.killpg(proc.pid,signal.SIGTERM)
  try:proc.wait(timeout=15)
  except subprocess.TimeoutExpired:
   raise RuntimeError(f'Local process {proc.pid} did not stop; inspect its private cluster before removing scratch')

def counts(kind,raw,code):
 expected=PHASES[kind]
 if kind in {'node','native_read','submission_priority','frozen_native_read','native_browsers'}:
  fields={}
  for field in ('tests','pass','fail','cancelled','skipped','todo'):
   found=re.findall(rf'^# {field} (\d+)\s*$',raw,flags=re.M)
   if len(found)!=1:return {'status':'FAIL','reason':'Missing TAP summary','exit_code':code}
   fields[field]=int(found[0])
  ok=code==0 and fields['tests']==fields['pass'] and fields['tests']>0 and (expected is None or fields['tests']==expected) and not any(fields[k] for k in ('fail','cancelled','skipped','todo'))
  return {'status':'PASS' if ok else 'FAIL','exit_code':code,**fields}
 found=re.findall(r'^Ran (\d+) tests? in [0-9.]+s\s*$',raw,flags=re.M)
 n=int(found[0]) if len(found)==1 else 0
 ok=code==0 and n==expected and re.search(r'^OK\s*$',raw,re.M) and not re.search(r'^OK\s*\(',raw,re.M)
 return {'status':'PASS' if ok else 'FAIL','tests':n,'expected_tests':expected,'exit_code':code}

def phase(kind,argv,root,env,output,result,*,poll=None):
 log=output/(kind+'.log');print('Running',kind,'—',log,flush=True)
 start=time.monotonic()
 with log.open('w') as stream:
  proc=subprocess.Popen([str(x) for x in argv],cwd=root,env=env,stdout=stream,stderr=subprocess.STDOUT,start_new_session=True)
  try:
   if poll is None:code=proc.wait(timeout=1800)
   else:
    deadline=time.monotonic()+1800
    while proc.poll() is None:
     poll()
     remaining=deadline-time.monotonic()
     if remaining<=0:raise subprocess.TimeoutExpired(argv,1800)
     try:proc.wait(timeout=min(0.1,remaining))
     except subprocess.TimeoutExpired:pass
    code=proc.returncode
  except BaseException:stop(proc);raise
 measured=counts(kind,log.read_text(errors='replace'),code)
 measured.update(log=log.name,log_sha256=base.sha256(log),seconds=round(time.monotonic()-start,3))
 result['phases'][kind]=measured;print(json.dumps(measured),flush=True)
 if measured['status']!='PASS':raise RuntimeError('Qualification failed: '+kind+'; inspect '+str(log))

def allocate_ports():
 sockets=[]
 try:
  for _ in range(6):
   s=socket.socket();s.bind(('127.0.0.1',0));sockets.append(s)
  return [s.getsockname()[1] for s in sockets]
 finally:
  for s in sockets:s.close()

def modules_at(repo,explicit):
 candidates=[explicit,os.environ.get('LTS_REVIEW_MODULES'),repo/'node_modules']
 for value in candidates:
  if not value:continue
  p=Path(value).expanduser().resolve()
  if all((p/x).is_file() for x in ('vite/package.json','typescript/package.json')):return p
 raise base.Blocked('Existing locked Vite and TypeScript dependencies required. Use --modules. No packages installed.')

def make_scratch_commit(root,env):
 git=shutil.which('git',path=env.get('PATH'))
 for args in (['init','-q'],['add','--all'],['-c','user.name=LTS Local Qualification','-c','user.email=local@invalid','-c','commit.gpgsign=false','-c','core.hooksPath=/dev/null','commit','-qm','Disposable native integration candidate']):
  base.invoke([git,*args],cwd=root,env=env,timeout=120)
 return base.invoke([git,'rev-parse','HEAD'],cwd=root,env=env)

def launch(mode,ports,root,env,output,pg,modules,children):
 site,reader,desk=ports
 launch_env={**env,'CPV1_PG_BINDIR':str(pg),'LTS_REVIEW_MODULES':str(modules),'LTS_REVIEW_PORT':str(site),
  'LTS_REVIEW_READER_PORT':str(reader),'LTS_REVIEW_DESK_PORT':str(desk),'LTS_EXPANSION_NATIVE':'1' if mode=='enabled' else '0'}
 log=output/(mode+'-native.log')
 with log.open('w') as stream:
  p=subprocess.Popen(['/bin/sh',str(root/'scripts/recognition-integration/launch.sh'),mode],cwd=root,env=launch_env,
   stdout=stream,stderr=subprocess.STDOUT,start_new_session=True)
 children.append(p)
 origin=f'http://127.0.0.1:{site}'
 deadline=time.monotonic()+900
 while time.monotonic()<deadline:
  if p.poll() is not None:raise RuntimeError(f'{mode} native launcher exited {p.returncode}; see {log}')
  content=log.read_text(errors='replace')
  if re.search(r'Native '+mode+r' review of [0-9a-f]{40} is at '+re.escape(origin)+r'/',content):
   pid=re.search(r'Shadow publisher PID ([0-9]+)',content)
   if mode=='enabled' and not pid:raise RuntimeError('No verified local publisher PID')
   print('Native',mode,'review:',origin,flush=True)
   return origin,pid.group(1) if pid else None
  time.sleep(0.5)
 raise RuntimeError(f'Native {mode} readiness check expired; inspect {log}')

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--repo',default='.');p.add_argument('--pg-bin');p.add_argument('--modules');p.add_argument('--playwright-module',help='Optional existing absolute Playwright module entry point');p.add_argument('--output',type=Path)
 mode=p.add_mutually_exclusive_group();mode.add_argument('--database-only',action='store_true');mode.add_argument('--preview',action='store_true');mode.add_argument('--offline-only',action='store_true')
 args=p.parse_args();repo=Path(args.repo).expanduser().resolve();env=base.clean_env();pg=None;scratch=None;children=[];preserve=False
 stamp=dt.datetime.now(dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ');output=(args.output or HERE/('native-results-'+stamp)).expanduser().resolve();output.mkdir(mode=0o700,parents=True,exist_ok=False)
 result={'base_revision':base.BASE,'overall':'BLOCKED','earned':False,'production_qualified':False,'simultaneous_mixed_writers_qualified':False,'phases':{k:{'status':'NOT_RUN'} for k in PHASES}};code=2
 try:
  manifest=json.loads((HERE/'package-manifest.json').read_text())
  if manifest['base_revision']!=base.BASE:raise base.Blocked('Wrong frozen revision')
  for rel,digest in manifest['files'].items():
   if base.sha256(HERE/rel)!=digest:raise base.Blocked('Package digest mismatch: '+rel)
  node=shutil.which('node',path=env.get('PATH'))
  if sys.version_info<(3,11) or not node:raise base.Blocked('Python 3.11+ and Node 22 required')
  result['node_version']=base.invoke([node,'--version'],env=env)
  if not result['node_version'].startswith('v22.'):raise base.Blocked('Node 22 required')
  base.invoke([node,'-e','require("node:sqlite")'],env=env)
  if not args.offline_only:
   pg,result['postgres_version']=base.find_pg16(args.pg_bin,env)
   if os.getuid()==0:raise base.Blocked('PostgreSQL requires normal non-root local account')
   env['CPV1_PG_BINDIR']=str(pg)
  browser_run=not args.database_only and not args.offline_only
  if browser_run:
   if sys.platform!='darwin' or not Path('/usr/bin/sandbox-exec').exists():raise base.Blocked('Frozen native launcher requires macOS and sandbox-exec; --database-only is available')
   modules=modules_at(repo,args.modules)
   if not args.preview:
    playwright=args.playwright_module or os.environ.get('PLAYWRIGHT_MODULE')
    if playwright:
     entry=Path(playwright).expanduser().resolve()
     if not entry.is_file():raise base.Blocked('Playwright module entry point not found')
     env['PLAYWRIGHT_MODULE']=str(entry)
    elif not (modules/'playwright/package.json').is_file():raise base.Blocked('Existing Playwright module required; use --playwright-module. No packages installed.')
  scratch=Path(tempfile.mkdtemp(prefix='lts-n-',dir='/tmp')).resolve();(scratch/'pg').mkdir(mode=0o700)
  env['LTS_EXPANSION_PG_SCRATCH']=str(scratch/'pg')
  base.ARCHIVE_PATHS=ARCHIVE;base.PINNED.update(native.PINS)
  root,stats=base.archive_frozen(repo,scratch,HERE/base.PATCH_NAME,env);result['source_archive']=stats
  native.prepare(root);result['sql_046_sha256']=base.sha256(root/'supabase/pending-review/046_recognition_expansion_journal_shadow.sql')
  if result['sql_046_sha256']!=native.SQL046:raise base.Blocked('Qualified migration 046 changed')
  if browser_run:
   result['scratch_revision']=make_scratch_commit(root,env)
   (root/'node_modules').symlink_to(modules,target_is_directory=True)
  if args.preview:
   ports=allocate_ports();enabled,_=launch('enabled',ports[:3],root,env,output,pg,modules,children)
   result['overall']='PREVIEW_ONLY';result['preview_url']=enabled;print('Open '+enabled+'/contributions — Ctrl-C to stop the private preview.',flush=True)
   try:rc=children[0].wait();code=0 if rc==0 else 1
   except KeyboardInterrupt:code=0
  else:
   phase('node',[node,'--test','tests/recognition-expansion.test.mjs','tests/recognition-expansion-processing.test.mjs'],root,env,output,result)
   phase('reference',[sys.executable,'-B','tests/test_recognition_expansion_journal_reference.py'],root,env,output,result)
   phase('native_read',[node,'--experimental-strip-types','--test','tests/recognition-expansion-native-read.test.mjs'],root,env,output,result)
   phase('submission_priority',[node,'--test','tests/recognition-submission-priority.test.mjs','tests/recognition-proof-shortening-priority.test.mjs'],root,env,output,result)
   phase('mixed_reference',[sys.executable,'-B','tests/test_recognition_expansion_native_reference.py'],root,env,output,result)
   phase('frozen_native_read',[node,'--experimental-strip-types','--test','tests/recognition-native-read.test.mjs'],root,env,output,result)
   if args.offline_only:raise base.Blocked('Offline checks only; PostgreSQL and browsers NOT_RUN')
   phase('postgres',[sys.executable,'-B','tests/test_recognition_expansion_postgres.py'],root,env,output,result)
   phase('mixed_postgres',[sys.executable,'-B','tests/test_recognition_expansion_native_postgres.py'],root,env,output,result)
   if args.database_only:raise base.Blocked('Database phases complete; native browsers NOT_RUN')
   ports=allocate_ports();enabled,pid=launch('enabled',ports[:3],root,env,output,pg,modules,children)
   publisher_launcher=children[-1]
   disabled,_=launch('disabled',ports[3:],root,env,output,pg,modules,children)
   control=PublisherControl(scratch/'withdrawal-control',publisher_launcher,pid,ports[1],env)
   browser_env={**env,'LTS_NATIVE_RECOGNITION_URL':enabled,'LTS_NATIVE_DISABLED_URL':disabled,'LTS_NATIVE_WITHDRAWAL_CONTROL_DIR':str(control.directory)}
   # Use the repository's existing network-isolation profile. No browser downloads.
   phase('native_browsers',['/usr/bin/sandbox-exec','-f',root/'scripts/recognition-integration/loopback.sb',node,'--test','tests/recognition-expansion-native.browser.test.mjs'],root,browser_env,output,result,poll=control.poll)
   control.finish();result['withdrawal_signal_delivered']=control.sent
   result['overall']='PASS_LOCAL_FENCED_NATIVE';code=0
 except base.Blocked as exc:result['reason']=str(exc);code=2
 except KeyboardInterrupt:result['overall']='INTERRUPTED';code=1
 except Exception as exc:result['overall']='FAIL';result['reason']=f'{type(exc).__name__}: {exc}';code=1
 finally:
  for child in reversed(children):
   try:stop(child)
   except Exception as exc:preserve=True;result['cleanup_warning']=str(exc);result['overall']='FAIL';code=1
  if scratch and pg:
   # Only clusters under this invocation's private test root; the frozen
   # launcher manages its own separate, private /private/tmp tree.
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
if __name__=='__main__':raise SystemExit(main())
