"""Exercise the actual fully composed runner's parser and execution anchors."""
import ast,contextlib,io,json,shutil,sys,tempfile,types,unittest,zipfile
from pathlib import Path
import run_e01_replay_admission as wrapper
HERE=Path(__file__).resolve().parent

def nested(archive,suffix):
    with zipfile.ZipFile(archive) as z:
        direct=[n for n in z.namelist() if n.endswith('/'+suffix)]
        if direct:
            if len(direct)!=1:raise ValueError('Ambiguous inherited source')
            return z.read(direct[0])
        for n in z.namelist():
            if n.endswith('.zip'):
                x=nested(io.BytesIO(z.read(n)),suffix)
                if x is not None:return x

def capture():
    captured={};orig=wrapper.extend_runner;saved=sys.argv[:]
    def hook(s):captured['before']=s;captured['after']=orig(s);return captured['after']
    wrapper.extend_runner=hook
    try:
        sys.argv=[str(HERE/'run_e01_replay_admission.py'),'--verify-only']
        with contextlib.redirect_stdout(io.StringIO()):
            if wrapper.main()!=0:raise ValueError('Nested runner failed')
    finally:wrapper.extend_runner=orig;sys.argv=saved
    return captured

class Runner(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source=capture();raw=nested(HERE/'ownership-browser-baseline.zip','base_qualification.py')
        base=types.ModuleType('actual_base');base.__file__=str(HERE/'base_qualification.py');exec(compile(raw,base.__file__,'exec'),base.__dict__)
        cls.tree=ast.parse(cls.source['after']);dispatcher=next(n for n in ast.walk(cls.tree) if isinstance(n,ast.FunctionDef) and n.name=='parse_counts');expected={'node':39,**wrapper.NEW};base.EXPECTED.update(expected);env={'base':base,'EXPECTED':expected,'original_parse':base.parse_counts};exec(compile(ast.Module(body=[dispatcher],type_ignores=[]),'<actual dispatcher>','exec'),env);cls.parse=staticmethod(env['parse_counts']);cls.base=base;cls.tap=(HERE/'evidence/attestations.log').read_text();cls.py=(HERE/'evidence/reference.log').read_text()
    def test_exact_tap_and_unittest_counts(self):
        for kind,s,count in (('e01_replay_attestations',self.tap,18),('e01_replay_reference',self.py,31)):
            result=self.parse(kind,s,0);self.assertEqual((result['status'],result['tests']),('PASS',count));self.assertEqual(result.get('pass',result.get('expected_tests')),count)
        self.assertEqual(self.base.EXPECTED['node'],39)
    def test_reject_bad_counts_and_outcomes(self):
        for key in ('fail','cancelled','skipped','todo'):
            self.assertEqual(self.parse('e01_replay_attestations',self.tap.replace('# '+key+' 0','# '+key+' 1'),0)['status'],'FAIL')
        self.assertEqual(self.parse('e01_replay_attestations',self.tap,1)['status'],'FAIL');self.assertEqual(self.parse('e01_replay_attestations',self.tap.replace('# tests 18','# tests 17'),0)['status'],'FAIL')
        self.assertEqual(self.parse('e01_replay_reference',self.py.replace('Ran 31 tests','Ran 30 tests'),0)['status'],'FAIL');self.assertEqual(self.parse('e01_replay_reference',self.py.replace('\nOK\n','\nOK (skipped=1)\n'),0)['status'],'FAIL')
    def test_dispatch_covers_all_node_phases(self):
        d=next(n for n in ast.walk(self.tree) if isinstance(n,ast.FunctionDef) and n.name=='parse_counts');allowed=set(ast.literal_eval(next(n for n in ast.walk(d) if isinstance(n,ast.If)).test.comparators[0]))|{'node'}
        actual={n.args[0].value for n in ast.walk(self.tree) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='phase' and len(n.args)==2 and isinstance(n.args[0],ast.Constant) and isinstance(n.args[1],ast.List) and n.args[1].elts and isinstance(n.args[1].elts[0],ast.Name) and n.args[1].elts[0].id=='node'};self.assertEqual(actual,allowed)
    def test_no_live_qualification_before_actual_phase(self):
        s=self.source['after'];self.assertLess(s.index("phase('e01_replay_attestations'"),s.index('if args.offline_only:raise Blocked'));self.assertLess(s.index("phase('e01_replay_postgres'"),s.index("result['e01_replay_admission_qualified']=True"));self.assertLess(s.index('ownership_browser_stage.run('),s.index("result['overall']='PASS_LOCAL_E01_REPLAY_ADMISSION_NONPOSTING'"));self.assertNotIn("result['e01_atomic_economic_replay_qualified']=True",s)
    def test_total_and_manifest(self):
        self.assertEqual(494+sum(wrapper.NEW.values()),544);self.assertGreater(wrapper.verify(),0);self.assertEqual(wrapper.sha(HERE/'ownership-browser-baseline.zip'),wrapper.BASELINE_SHA)
    def test_real_node_phase_count(self):
        node=shutil.which('node');self.assertIsNotNone(node);original=self.base.parse_counts
        try:
            self.base.parse_counts=self.parse
            # The preparation workspace contains the exact inherited wire helper.
            # Reconstruct a minimal isolated Node tree from the embedded archive.
            with tempfile.TemporaryDirectory() as tmp:
                root=Path(tmp);shutil.copytree(HERE/'additions',root/'site');site=root/'site'
                wire=nested(HERE/'ownership-browser-baseline.zip','lib/recognition/expansion/wire.mjs')
                # Older baseline packages may carry this exact helper as a patch.
                if wire is None:
                    patch=nested(HERE/'ownership-browser-baseline.zip','lts-recognition-journal-qualification.patch')
                    if patch is None:raise ValueError('Missing inherited wire source')
                    lines=patch.decode().splitlines();header='+++ b/lib/recognition/expansion/wire.mjs';i=lines.index(header)+1;out=[]
                    for line in lines[i:]:
                        if line.startswith('diff --git '):break
                        if line.startswith('+'):out.append(line[1:])
                    wire=('\n'.join(out)+'\n').encode()
                (site/'lib/recognition/expansion/wire.mjs').write_bytes(wire)
                r=self.base.run_phase('e01_replay_attestations',[node,'--test','--test-reporter=tap','tests/recognition-e01-replay-attestations.test.mjs'],site,self.base.clean_env(),root);self.assertEqual((r['status'],r['tests'],r['pass']),('PASS',18,18))
        finally:self.base.parse_counts=original
if __name__=='__main__':unittest.main(verbosity=2)
