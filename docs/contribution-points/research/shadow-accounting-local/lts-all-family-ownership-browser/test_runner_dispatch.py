import ast, contextlib, io, json, shutil, sys, tempfile, types, unittest, zipfile
from pathlib import Path
import run_ownership_browser as wrapper
import ownership_browser_stage as stage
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
    capture={};orig=wrapper.extend_runner;saved=sys.argv[:]
    def hook(s):capture['before']=s;capture['after']=orig(s);return capture['after']
    wrapper.extend_runner=hook
    try:
        sys.argv=[str(HERE/'run_ownership_browser.py'),'--verify-only']
        with contextlib.redirect_stdout(io.StringIO()):
            if wrapper.main()!=0:raise ValueError('Nested runner failed')
    finally:wrapper.extend_runner=orig;sys.argv=saved
    return capture

class Runner(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source=capture();raw=nested(HERE/'native-release-v2-baseline.zip','base_qualification.py');base=types.ModuleType('actual_base');base.__file__=str(HERE/'base_qualification.py');exec(compile(raw,base.__file__,'exec'),base.__dict__)
        cls.tree=ast.parse(cls.source['after']);dispatcher=next(n for n in ast.walk(cls.tree) if isinstance(n,ast.FunctionDef) and n.name=='parse_counts');expected={'node':39,'ownership_browser_control':12,'ownership_browser_contract':12,'ownership_release_model':20};base.EXPECTED.update(expected);env={'base':base,'EXPECTED':expected,'original_parse':base.parse_counts};exec(compile(ast.Module(body=[dispatcher],type_ignores=[]),'<actual dispatcher>','exec'),env);cls.parse=staticmethod(env['parse_counts']);cls.base=base
        inherited=ast.parse(nested(HERE/'native-release-v2-baseline.zip','run_native.py'));counts=next(n for n in ast.walk(inherited) if isinstance(n,ast.FunctionDef) and n.name=='counts');import re
        env={'re':re,'PHASES':{'native_browsers':11}};exec(compile(ast.Module(body=[counts],type_ignores=[]),'<actual live parser>','exec'),env);cls.live=staticmethod(env['counts']);cls.tap=(HERE/'evidence/contract.log').read_text()
    def test_exact_tap_and_unittest_counts(self):
        self.assertEqual(self.parse('ownership_browser_contract',self.tap,0)['status'],'PASS');self.assertEqual(self.parse('ownership_browser_control',(HERE/'evidence/control.log').read_text(),0)['status'],'PASS');self.assertEqual(self.base.EXPECTED['node'],39)
    def test_reject_bad_counts_and_outcomes(self):
        for key in ('fail','cancelled','skipped','todo'):
            with self.subTest(key=key):self.assertEqual(self.parse('ownership_browser_contract',self.tap.replace('# '+key+' 0','# '+key+' 1'),0)['status'],'FAIL')
        self.assertEqual(self.parse('ownership_browser_contract',self.tap,1)['status'],'FAIL');self.assertEqual(self.parse('ownership_browser_contract',self.tap.replace('# tests 12','# tests 11'),0)['status'],'FAIL')
    def test_live_count_exact(self):
        s=self.tap.replace('# tests 12','# tests 11').replace('# pass 12','# pass 11');self.assertEqual(self.live('native_browsers',s,0)['status'],'PASS');self.assertEqual(self.live('native_browsers',self.tap,0)['status'],'FAIL');self.assertEqual(self.live('native_browsers',s.replace('# skipped 0','# skipped 1'),0)['status'],'FAIL')
    def test_dispatch_covers_all_node_phases(self):
        d=next(n for n in ast.walk(self.tree) if isinstance(n,ast.FunctionDef) and n.name=='parse_counts');allowed=set(ast.literal_eval(next(n for n in ast.walk(d) if isinstance(n,ast.If)).test.comparators[0]))|{'node'}
        actual={n.args[0].value for n in ast.walk(self.tree) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='phase' and len(n.args)==2 and isinstance(n.args[0],ast.Constant) and isinstance(n.args[1],ast.List) and n.args[1].elts and isinstance(n.args[1].elts[0],ast.Name) and n.args[1].elts[0].id=='node'};self.assertEqual(actual,allowed)
    def test_release_before_live_and_flag_after_success(self):
        s=self.source['after'];self.assertLess(s.index("phase('ownership_native_release_postgres'"),s.index('ownership_browser_stage.run('));self.assertLess(s.index('ownership_browser_stage.run('),s.index("result['overall']='PASS_LOCAL_ALL_FAMILY_FIRST_OWNERSHIP_NATIVE_BROWSER'"));self.assertNotIn("result['all_family_first_ownership_browser_qualified']=True",s)
    def test_launcher_hook_exact(self):
        old='command "$harness/revision_browser_service.py" --port';self.assertEqual(stage.hook_launcher(old),'command "$harness/ownership_browser_service.py" --port')
        for bad in ('wrong',old+old):
            with self.assertRaises(ValueError):stage.hook_launcher(bad)
    def test_real_node_phase_count(self):
        node=shutil.which('node');self.assertIsNotNone(node);original=self.base.parse_counts
        try:
            self.base.parse_counts=self.parse
            with tempfile.TemporaryDirectory() as tmp:
                r=self.base.run_phase('ownership_browser_contract',[node,'--test','--test-reporter=tap','tests/recognition-ownership-browser-state.test.mjs'],HERE/'additions',self.base.clean_env(),Path(tmp));self.assertEqual((r['status'],r['tests'],r['pass']),('PASS',12,12))
        finally:self.base.parse_counts=original
if __name__=='__main__':unittest.main(verbosity=2)
