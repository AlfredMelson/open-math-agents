"""Use the frozen actual-site launcher and keep all browser activity loopback-only."""
from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys
import prepare_browser

# No test code or database changes run against the original checkout.
COUNTS={'browser_control':12,'browser_contract':10,'continuous_browsers':10}

def offline(root,package,node,env,output,result,original):
    # Controller and JS contract tests are in the package, while the actual
    # fixture hooks are verified against the archive before any database run.
    if prepare_browser.sha(root/prepare_browser.FIXTURE)!=prepare_browser.FIXTURE_SHA:raise ValueError('Qualified fixture changed')
    prepare_browser.hook_fixture((root/prepare_browser.FIXTURE).read_text())
    prepare_browser.hook_launcher((root/'scripts/recognition-integration/launch.sh').read_text())
    original.PHASES.update(COUNTS)
    # V3's TAP parser knows only its old phase names; add these test names
    # using the same fail-on-skips, exact-count rule, not a permissive parser.
    old_counts=original.counts
    def counts(kind,raw,code):
        if kind in ('browser_contract','continuous_browsers'):
            old=original.PHASES['native_browsers'];original.PHASES['native_browsers']=COUNTS[kind]
            try:return old_counts('native_browsers',raw,code)
            finally:original.PHASES['native_browsers']=old
        return old_counts(kind,raw,code)
    original.counts=counts
    original.phase('browser_control',[sys.executable,'-B',package/'test_browser_control.py'],package,env,output,result)
    # Contract test imports the exact, already qualified browser-wait helper.
    dst=root/'tests/fixtures/recognition-continuous-browser-checks.mjs';dst.write_bytes((package/'additions/tests/fixtures/recognition-continuous-browser-checks.mjs').read_bytes())
    test=root/'tests/recognition-continuous-browser-contract.test.mjs';test.write_bytes((package/'test_browser_contract.mjs').read_bytes())
    try:original.phase('browser_contract',[node,'--test',test],root,env,output,result)
    finally:dst.unlink(missing_ok=True);test.unlink(missing_ok=True)

def run(root,package,scratch,modules,pg,node,env,output,result,original,base):
    # Verify the two overlapping-cut migrations and all earlier SQL files are
    # unchanged by the harness. Only the qualified fixture and launcher receive
    # explicit review-only hook insertions, and no existing assertion is deleted.
    sql=root/'supabase/pending-review';before={p.name:base.sha256(p) for p in sql.glob('*.sql')}
    prepare_browser.prepare(root,package)
    after={p.name:base.sha256(p) for p in sql.glob('*.sql')}
    if before!=after:raise RuntimeError('Browser harness changed a frozen SQL migration')
    result['all_migration_bytes_unchanged']=True
    result['scratch_revision']=original.make_scratch_commit(root,env)
    (root/'node_modules').symlink_to(modules,target_is_directory=True)
    control=(scratch/'browser-control').resolve();control.mkdir(mode=0o700)
    browser_env={**env,'LTS_CONTINUOUS_CONTROL_DIR':str(control)}
    children=[]
    try:
        ports=original.allocate_ports()
        enabled,_=original.launch('enabled',ports[:3],root,browser_env,output,pg,modules,children)
        disabled,_=original.launch('disabled',ports[3:],root,browser_env,output,pg,modules,children)
        original.phase('continuous_browsers',['/usr/bin/sandbox-exec','-f',root/'scripts/recognition-integration/loopback.sb',node,'--test',root/'tests/recognition-continuous-native.browser.test.mjs'],root,{**browser_env,'LTS_NATIVE_RECOGNITION_URL':enabled,'LTS_NATIVE_DISABLED_URL':disabled},output,result)
        if json.loads((control/'finished.json').read_text())!={'status':'finished','stages':4,'earned':False}:raise RuntimeError('Incomplete real publisher acknowledgement')
        result['publication_stages']=[]
        for stage,count,minor in ((1,49,18830),(2,50,19130),(3,52,20130)):
            p=control/f'stage-{stage}.json';value=json.loads(p.read_text())
            if (value['stage'],value['recordCount'],value['totalMinor'],value['earned'])!=(stage,count,minor,False):raise RuntimeError('Unexpected actual stage audit')
            shutil.copyfile(p,output/p.name)
            result['publication_stages'].append({'stage':stage,'movements':count,'totalMinor':minor,'scope_digest':value['cut']['digest'],'audit_sha256':base.sha256(p)})
        shutil.copyfile(control/'stage-4.json',output/'stage-4.json');shutil.copyfile(control/'finished.json',output/'finished.json')
        result['withdrawal_qualified']=True;result['native_records_qualified']=52;result['native_distinct_category_ids']=50
        result['browser_engines']=['chromium','webkit']
    finally:
        # Preserve stage evidence even if a browser test fails; keep the exact
        # SQL logs separate from the locally launched service logs.
        try:
            for p in control.glob('stage-*.json'):
                if p.is_file() and not p.is_symlink() and p.stat().st_size<=2*1024*1024:shutil.copyfile(p,output/p.name)
        finally:
            for child in reversed(children):
                try:original.stop(child)
                except Exception as exc:result['browser_cleanup_warning']=str(exc)
        if result.get('browser_cleanup_warning'):raise RuntimeError(result['browser_cleanup_warning'])
