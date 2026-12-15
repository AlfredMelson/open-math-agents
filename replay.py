"""Only generated workloads. Two slots, a fresh sandbox per check, identical arrival order."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import runpy, os, json, shutil, tempfile, time, subprocess, hashlib, sys
from threading import Lock
lock=Lock()
def log(tag,row):
    with lock:print(tag+' '+json.dumps(row),flush=True)
def blocks():
    return [int(x) for x in Path('/sys/block/vda/stat').read_text().split()] if Path('/sys/block/vda/stat').is_file() else []
root=Path.cwd()
fixture=runpy.run_path('tests/test_check_staging.py')
DIRECT="""import OMAStatements.S_staging_fixture
theorem OMA.solution : type_of% @OMA.S_staging_fixture.main := by
  intro n
  exact Nat.zero_add _
"""
dense=DIRECT.replace('theorem OMA.solution',''.join(
            f'theorem arithmetic{i} (n : Nat) : (n + {i}) + 0 = n + {i} := by\n'
            f'  have h : ∀ a : Nat, a + 0 = a := by intro a; exact Nat.add_zero a\n'
            f'  have h₁ : (n + {i}) + 0 = n + {i} := h (n + {i})\n'
            f'  have h₂ : n + {i} = n + {i} := rfl\n'
            f'  exact Eq.trans h₁ h₂\n\n' for i in range(2048))+'theorem OMA.solution')

rich=dense.encode()
assert 524288<len(rich)<=1048576
def pad(text,n):
    b=(text+'-- ∀ ').encode().ljust(n)
    assert len(b)==n
    return b
step=fixture['PROOF']
jobs={'direct':DIRECT.encode(),'step':step.encode(),'edge':pad(DIRECT,524288),
      'large':rich,'exact':pad(step,1048576),'cross':pad(DIRECT,524289),
      'bad':pad(DIRECT.replace('exact Nat.zero_add _','exact True.intro'),524289),
      'over':pad(step,1048577)}
def run(v,tag,i,k,start):
    begin=time.monotonic()
    with tempfile.TemporaryDirectory() as d:
        w=Path(d)
        repo=w/'root'
        shutil.copytree(root/'tools',repo/'tools')
        shutil.copyfile(root/v,repo/'tools/lint.py')
        (w/'out').mkdir()
        f=fixture['SUBMISSION'] if k in ('step','exact','over') else 'proofs/staging-fixture.lean'
        (w/'file').write_text(f)
        for p,body in {'data/catalog.json':json.dumps({'meta':{'upstreamCommit':os.environ['PIN']},'problems':[]}),
                       'data/extra.json':json.dumps({'problems':[{'id':'staging-fixture'}]}),
                       'statements/staging-fixture.lean':fixture['STATEMENT'],
                       'reductions/staging-fixture.R1.lean':fixture['REDUCTION'],
                       'reductions/staging-fixture.R1.H1.R1.lean':fixture['NESTED_REDUCTION']}.items():
            (repo/p).parent.mkdir(exist_ok=True)
            (repo/p).write_text(body)
        (repo/f).parent.mkdir()
        (repo/f).write_bytes(jobs[k])
        result=subprocess.run(['bash',root/'one.sh'],cwd=w,timeout=3500)
        if result.returncode:
            for file in ('lint.log','sandbox.log','tail'):
                if (w/file).exists():print((w/file).read_text()[-1200:])
            result.check_returncode()
        verdict=json.loads((w/'verdict.json').read_text())
        stats=(w/'times').read_text().strip()
        end=time.monotonic()
        size=k=='over' or (v in ('old','bounded') and len(jobs[k])>524288)
        reason=verdict['reason']
        outcome='size' if reason.startswith('lint: file larger') else verdict['verdict']
        row=dict(version=v,burst=tag,i=i,kind=k,n=len(jobs[k]),sha=hashlib.sha256(jobs[k]).hexdigest(),begin=round(begin-start,3),end=round(end-start,3),stats=stats,outcome=outcome)
        if (w/'counters').exists():
            row['counters']=(w/'counters').read_text().splitlines()
        row['reason']=reason[:120]
        row['solo_if_overlap']=(w/'retry').exists()
        log('ROW',row)
        expected='size' if size else 'rejected' if k=='bad' else 'accepted'
        if outcome!=expected:print(reason,verdict.get('log','')[-1500:])
        assert outcome==expected and (repo/f).read_bytes()==jobs[k]
        if not size:
            assert 'counters' in row and 'lean=' in stats and 'maxrss_mb=' in stats and (w/'state/cap.ok').exists()
            if k!='bad':assert reason.startswith('kernel accepted; axioms within')
        return row
with ThreadPoolExecutor(2) as pool:
    def replay(v,tag,order):
        before=blocks()
        start=time.monotonic()
        pending=[]
        for i,k in enumerate(order):
            time.sleep(max(0,start+i*.1-time.monotonic()))
            pending.append(pool.submit(run,v,tag,i,k,start))
        for p in pending:p.result()
        log('GROUP',dict(version=v,burst=tag,stat_delta=[x-y for x,y in zip(blocks(),before)]))
    replay('old','prior',['cross'])
    replay('bounded','warm',['direct'])
    replay('tools/lint.py','draft',['cross','bad','exact','over'])
    replay('integrated','controls',['bad','over'])
    jobs['full']=pad(DIRECT,1048576)
    replay('integrated','direct1m',['full'])
    for trial,versions in enumerate([['bounded','integrated'],['integrated','bounded']]):
        for version in versions:
            replay(version,'ordinary'+str(trial),['direct','step','edge','step'])
            replay(version,'mixed'+str(trial),['direct','step','large','direct','step','edge','exact','step','direct','direct'])
