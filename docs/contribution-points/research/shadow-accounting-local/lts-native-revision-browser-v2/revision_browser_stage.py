"""Run after (not instead of) all 248 qualified tests. Scratch-only browser harness."""
from pathlib import Path
import hashlib,json,os,shutil,sys
HERE=Path(__file__).resolve().parent
FIXTURE='tests/test_recognition_revision_publication_postgres.py'
FIXTURE_SHA='48eb0b3768eadc4b7441f7e834b9b9ba96d06416c6405b60c80aac75079bb565'
COUNTS={'revision_browser_control':10,'revision_browser_contract':21,'revision_browsers':15}

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def unique(s,old,new):
    if s.count(old)!=1:raise ValueError('Expected unique revision browser hook: '+old[:100])
    return s.replace(old,new,1)

def hook_fixture(s):
    return unique(s,"reader=RecordReader(pub,records,READER,'a'*64,comparison_witnesses={},already_installed=True)","reader=RecordReader(pub,records,READER,getattr(self,'native_browser_token','a'*64),comparison_witnesses={},already_installed=True)")
def hook_launcher(s):
    return unique(s,'"$harness/continuous_browser_service.py"','"$harness/revision_browser_service.py"')

def offline(root,package,node,env,output,result,original):
    # The unmodified inherited test remains the source of the DB scenario.
    if sha(root/FIXTURE)!=FIXTURE_SHA:raise ValueError('Qualified revision fixture changed')
    hook_fixture((root/FIXTURE).read_text())
    import prepare_browser
    hook_launcher(prepare_browser.hook_launcher((root/'scripts/recognition-integration/launch.sh').read_text()))
    original.PHASES.update(COUNTS)
    old_counts=original.counts
    def counts(kind,raw,code):
        if kind in ('revision_browser_contract','revision_browsers'):
            # The inherited wrapper treats native_browsers as TAP and reads the
            # exact count; never alter skip or failure behavior.
            previous=original.PHASES['native_browsers'];original.PHASES['native_browsers']=COUNTS[kind]
            try:return old_counts('native_browsers',raw,code)
            finally:original.PHASES['native_browsers']=previous
        return old_counts(kind,raw,code)
    original.counts=counts
    # Tests in an isolated temp tree use the exact qualified helper sources.
    original.phase('revision_browser_control',[sys.executable,'-B',HERE/'test_revision_browser_control.py',package],HERE,env,output,result)
    original.phase('revision_browser_contract',[node,'--experimental-strip-types','--test',HERE/'test_revision_browser_contract.mjs',HERE/'test_native_route_contract.mjs'],HERE,{**env,'LTS_BASE_BROWSER_PACKAGE':str(package),'LTS_BASE_BROWSER_CONTROLS':str(root/'tests/fixtures/recognition-native-browser-controls.mjs'),'LTS_NATIVE_ROUTE':str(root/'app/api/recognition/route.ts'),'LTS_NATIVE_READ_MODEL':str(root/'lib/recognition/read-model.ts')},output,result)

def run(root,package,scratch,modules,pg,node,env,output,result,original,base):
    # Prior live browsers have closed; preserve their logs and evidence. Keep
    # every migration, application file and all previously qualified tests.
    sql=root/'supabase/pending-review';before={p.name:base.sha256(p) for p in sql.glob('*.sql')}
    fixture=root/FIXTURE
    if sha(fixture)!=FIXTURE_SHA:raise ValueError('Qualified revision fixture changed before browser preparation')
    fixture.write_text(hook_fixture(fixture.read_text()))
    launcher=root/'scripts/recognition-integration/launch.sh';launcher.write_text(hook_launcher(launcher.read_text()))
    for src in sorted((HERE/'additions').rglob('*')):
        if src.is_file():
            dst=root/src.relative_to(HERE/'additions');dst.parent.mkdir(parents=True,exist_ok=True)
            if dst.exists() or dst.is_symlink():raise ValueError('Unexpected revision browser addition: '+str(dst))
            shutil.copyfile(src,dst)
    if before!={p.name:base.sha256(p) for p in sql.glob('*.sql')}:raise RuntimeError('Revision browser harness modified SQL')
    # Prior stage already created node_modules link. Do not commit the link or
    # any real dependencies; restore only the original verified link.
    link=root/'node_modules'
    if not link.is_symlink() or link.resolve()!=modules.resolve():raise ValueError('Scratch dependency link changed')
    link.unlink()
    try:result['revision_browser_scratch_revision']=original.make_scratch_commit(root,env)
    finally:link.symlink_to(modules,target_is_directory=True)
    control=(scratch/'revision-browser-control').resolve();control.mkdir(mode=0o700)
    logs=output/'revision-browser-launch';logs.mkdir(mode=0o700)
    browser_env={**env,'LTS_CONTINUOUS_CONTROL_DIR':str(control)};children=[]
    try:
        ports=original.allocate_ports();enabled,_=original.launch('enabled',ports[:3],root,browser_env,logs,pg,modules,children)
        original.phase('revision_browsers',['/usr/bin/sandbox-exec','-f',root/'scripts/recognition-integration/loopback.sb',node,'--test',root/'tests/recognition-revision-native.browser.test.mjs'],root,{**browser_env,'LTS_NATIVE_RECOGNITION_URL':enabled},output,result)
        if json.loads((control/'finished.json').read_text())!={'status':'finished','stages':7,'earned':False}:raise RuntimeError('Incomplete real revision publisher acknowledgement')
        result['revision_publication_stages']=[]
        for stage,amount,total,count,movements in ((1,1000,1000,1,1),(2,1000,1300,2,2),(3,300,600,2,3),(4,300,600,2,4),(5,1000,1300,2,5),(6,0,300,2,6)):
            p=control/f'stage-{stage}.json';v=json.loads(p.read_text());head=next(r for r in v['records'] if r['id']==v['workId'])
            if (v['stage'],head['valuation']['amountMinor'],v['totalMinor'],v['recordCount'],v['movements'],v['earned'])!=(stage,amount,total,count,movements,False):raise RuntimeError('Unexpected real revision stage audit')
            result['revision_publication_stages'].append({'stage':stage,'head_minor':amount,'total_minor':total,'current_heads':count,'journal_movements':movements,'scope_digest':v['cut']['digest'],'audit_sha256':base.sha256(p)})
        if json.loads((control/'stage-7.json').read_text())!={'stage':7,'status':'withdrawn','earned':False}:raise RuntimeError('Missing actual withdrawal')
        shutil.copyfile(control/'finished.json',output/'revision-finished.json')
    finally:
        try:
            for p in control.glob('stage-*.json'):
                if p.is_file() and not p.is_symlink() and p.stat().st_size<=2*1024*1024:shutil.copyfile(p,output/('revision-'+p.name))
        finally:
            for child in reversed(children):
                try:original.stop(child)
                except Exception as exc:result['browser_cleanup_warning']=str(exc)
        if result.get('browser_cleanup_warning'):
            raise RuntimeError(result['browser_cleanup_warning'])
    # Only after evidence preservation and successful launcher cleanup.
    result['native_revision_browser_qualified']=True;result['native_revision_browser_engines']=['chromium','webkit'];result['revision_browser_migration_bytes_unchanged']=True
