"""Extend the existing isolated native launcher only after the 459-test run."""
from pathlib import Path
import hashlib,importlib.util,json,shutil,sys
HERE=Path(__file__).resolve().parent
FIXTURE='tests/test_recognition_ownership_native_release_postgres.py'
FIXTURE_SHA='d8cc87912454ed29d97d35ebdae064cd1ac249ec4022948c40ec324f09c0c553'
MODELS=('lib/recognition/read-model.ts','lib/recognition/expansion/marginal-public-read.ts')
PHASE='ownership_browsers';COUNT=11

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def unique(s,a,b):
    if s.count(a)!=1:raise ValueError('Expected unique ownership browser hook: '+a[:100])
    return s.replace(a,b,1)

def hook_launcher(s):return unique(s,'"$harness/revision_browser_service.py"','"$harness/ownership_browser_service.py"')

def run(root,package,scratch,modules,pg,node,env,output,result,original,base):
    if sha(root/FIXTURE)!=FIXTURE_SHA:raise ValueError('Qualified 059 release fixture changed')
    migrations=root/'supabase/pending-review';before={p.name:sha(p) for p in migrations.glob('*.sql')}
    # The release test's own verified patch is used for the real site's build;
    # the live fixture replays it on these exact original bytes and compares.
    originals={p:(root/p).read_text() for p in MODELS}
    proof=root/'scripts/recognition-integration/ownership-browser-originals.json'
    if proof.exists() or proof.is_symlink():raise ValueError('Unexpected prior model patch proof')
    proof.write_text(json.dumps(originals,sort_keys=True,separators=(',',':')))
    spec=importlib.util.spec_from_file_location('ownership_browser_exact_prepare',root/'scripts/recognition-expansion/prepare_ownership_release.py');prep=importlib.util.module_from_spec(spec);spec.loader.exec_module(prep);prep.prepare(root)
    launcher=root/'scripts/recognition-integration/launch.sh';launcher.write_text(hook_launcher(launcher.read_text()))
    if before!={p.name:sha(p) for p in migrations.glob('*.sql')}:raise ValueError('Ownership browser harness changed SQL')
    link=root/'node_modules'
    if not link.is_symlink() or link.resolve()!=modules.resolve():raise ValueError('Scratch dependency link changed')
    link.unlink()
    try:result['ownership_browser_scratch_revision']=original.make_scratch_commit(root,env)
    finally:link.symlink_to(modules,target_is_directory=True)
    git=shutil.which('git',path=env.get('PATH'))
    for rel in (*MODELS,proof.relative_to(root).as_posix(),FIXTURE,'scripts/recognition-integration/ownership_browser_service.py','tests/recognition-ownership-native.browser.test.mjs'):
        base.invoke([git,'cat-file','-e','HEAD:'+rel],cwd=root,env=env,timeout=15)
    control=(scratch/'ownership-browser-control').resolve();control.mkdir(mode=0o700)
    logs=output/'ownership-browser-launch';logs.mkdir(mode=0o700)
    browser_env={**env,'LTS_CONTINUOUS_CONTROL_DIR':str(control)};children=[]
    original.PHASES[PHASE]=COUNT
    old_counts=original.counts
    def counts(kind,raw,code):
        if kind==PHASE:
            previous=original.PHASES['native_browsers'];original.PHASES['native_browsers']=COUNT
            try:return old_counts('native_browsers',raw,code)
            finally:original.PHASES['native_browsers']=previous
        return old_counts(kind,raw,code)
    original.counts=counts
    result['phases'][PHASE]={'status':'NOT_RUN'}
    try:
        ports=original.allocate_ports();enabled,_=original.launch('enabled',ports[:3],root,browser_env,logs,pg,modules,children)
        # Only now start the real fixture, so the fixed certificate cannot
        # expire while the website is being compiled or seeded.
        sys.path.insert(0,str(root/'scripts/recognition-integration'))
        from ownership_browser_control import publish_file
        publish_file(control/'start.request','start\n')
        original.phase(PHASE,['/usr/bin/sandbox-exec','-f',root/'scripts/recognition-integration/loopback.sb',node,'--test','--test-reporter=tap',root/'tests/recognition-ownership-native.browser.test.mjs'],root,{**browser_env,'LTS_NATIVE_RECOGNITION_URL':enabled},output,result)
        if json.loads((control/'finished.json').read_text())!={'status':'finished','stages':2,'earned':False}:raise RuntimeError('Missing actual ownership service completion')
        if json.loads((control/'stage-2.json').read_text())!={'stage':2,'status':'withdrawn','earned':False}:raise RuntimeError('Missing actual withdrawal')
        value=json.loads((control/'stage-1.json').read_text())
        if (value['recordCount'],value['corrected'],value['movements'],value['currentShares'],value['totalMinor'],value['earned'])!=(52,4,56,104,20130,False):raise RuntimeError('Wrong certified browser evidence')
        if (control/'failed.json').exists():raise RuntimeError('Ownership browser service reported failure')
        result['ownership_browser_census']={k:value[k] for k in ('recordCount','corrected','movements','currentShares','totalMinor','earned')}
        result['ownership_browser_census']['audit_sha256']=sha(control/'stage-1.json')
        result['ownership_browser_census']['cut']=value['cut']
    finally:
        original.counts=old_counts
        try:
            for child in reversed(children):
                try:original.stop(child)
                except Exception as exc:result['browser_cleanup_warning']=str(exc)
        finally:
            for name in ('stage-1.json','stage-2.json','finished.json','failed.json','service.log'):
                p=control/name
                if p.is_file() and not p.is_symlink() and p.stat().st_size<=8*1024*1024:shutil.copyfile(p,output/('ownership-browser-'+name))
        if result.get('browser_cleanup_warning'):raise RuntimeError(result['browser_cleanup_warning'])
    if before!={p.name:sha(p) for p in migrations.glob('*.sql')}:raise RuntimeError('Migration bytes changed during browser rehearsal')
    result['all_family_first_ownership_browser_qualified']=True
    result['ownership_browser_engines']=['chromium','webkit'];result['ownership_browser_migration_bytes_unchanged']=True
