#!/usr/bin/env python3
"""Exercise the exact composed runner's phase dispatcher and inherited parser.
This is a runner regression check, not an additional release qualification phase.
"""
import ast
import contextlib
import io
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile
import types
import unittest
import zipfile

import run_native_release as release

HERE = Path(__file__).resolve().parent
PHASE = 'ownership_release_model'


def find_nested_file(archive, suffix):
    with zipfile.ZipFile(archive) as z:
        direct = [n for n in z.namelist() if n.endswith('/' + suffix)]
        if len(direct) == 1:
            return z.read(direct[0])
        if direct:
            raise AssertionError(f'Ambiguous {suffix}')
        for name in z.namelist():
            if name.endswith('.zip'):
                value = find_nested_file(io.BytesIO(z.read(name)), suffix)
                if value is not None:
                    return value
    return None


def capture():
    captured = {}
    original = release.extend_runner
    def wrapped(source):
        captured['before'] = source
        captured['after'] = original(source)
        return captured['after']
    release.extend_runner = wrapped
    saved = sys.argv[:]
    try:
        sys.argv = [str(HERE / 'run_native_release.py'), '--verify-only']
        with contextlib.redirect_stdout(io.StringIO()):
            if release.main() != 0:
                raise AssertionError('Nested runner verification did not pass')
    finally:
        sys.argv = saved
        release.extend_runner = original
    if not captured:
        raise AssertionError('No fully composed runner captured')
    return captured


def make_dispatch(source, base):
    tree = ast.parse(source)
    found = [n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef) and n.name == 'parse_counts']
    if len(found) != 1:
        raise AssertionError('Expected exactly one dispatcher')
    # Use the actual composed dispatch function, not a second implementation.
    expected = {'node': 39, 'overlap_node': 17, 'admission_node': 16,
                'correction_node': 10, 'revision_node': 10,
                'universal_successor_node': 10, 'revision_native_node': 13,
                'ownership_preflight_node': 21, PHASE: 20,
                'ownership_release_reference': 22}
    base.EXPECTED.update(expected)
    env = {'base': base, 'EXPECTED': expected, 'original_parse': base._original_parse}
    exec(compile(ast.Module(body=found, type_ignores=[]), '<composed dispatcher>', 'exec'), env)
    return env['parse_counts']


class RunnerDispatch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = capture()
        raw = find_nested_file(HERE / 'native-staging-baseline.zip', 'base_qualification.py')
        if raw is None:
            raise AssertionError('Missing inherited qualification parser')
        base = types.ModuleType('actual_inherited_base')
        base.__file__ = str(HERE / 'base_qualification.py')
        exec(compile(raw, base.__file__, 'exec'), base.__dict__)
        base._original_parse = base.parse_counts
        cls.base = base
        cls.before = staticmethod(make_dispatch(cls.source['before'], base))
        cls.after = staticmethod(make_dispatch(cls.source['after'], base))
        cls.log = (HERE / 'evidence/release-model.log').read_text()

    def test_reproduce_v1_misclassification(self):
        r = self.before(PHASE, self.log, 0)
        self.assertEqual((r['status'], r['tests']), ('FAIL', 0))

    def test_correct_v2_classification(self):
        r = self.after(PHASE, self.log, 0)
        self.assertEqual((r['status'], r['tests'], r['pass']), ('PASS', 20, 20))
        self.assertEqual(self.base.EXPECTED['node'], 39)

    def test_real_node_phase_and_log(self):
        node = shutil.which('node')
        self.assertIsNotNone(node, 'Node 22 is required for this regression check')
        calls = [n for n in ast.walk(ast.parse(self.source['after']))
                 if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == 'phase'
                 and n.args and isinstance(n.args[0], ast.Constant) and n.args[0].value == PHASE]
        self.assertEqual(len(calls), 1)
        argv = eval(compile(ast.Expression(calls[0].args[1]), '<actual phase arguments>', 'eval'), {'node': node, '__builtins__': {}})
        self.assertIn('--test-reporter=tap', argv)
        with tempfile.TemporaryDirectory(prefix='lts-release-dispatch-') as tmp:
            original = self.base.parse_counts
            try:
                self.base.parse_counts = self.after
                result = self.base.run_phase(PHASE, argv, HERE / 'additions', self.base.clean_env(), Path(tmp))
            finally:
                self.base.parse_counts = original
            self.assertEqual((result['status'], result['exit_code'], result['tests'], result['pass']), ('PASS', 0, 20, 20))
            self.assertEqual(result['log_sha256'], self.base.sha256(Path(tmp) / result['log']))

    def test_wrong_exit(self):
        self.assertEqual(self.after(PHASE, self.log, 1)['status'], 'FAIL')

    def test_reject_wrong_counts(self):
        for n in (0, 19, 21):
            with self.subTest(count=n):
                log = self.log.replace('# tests 20', f'# tests {n}').replace('# pass 20', f'# pass {n}')
                self.assertEqual(self.after(PHASE, log, 0)['status'], 'FAIL')

    def test_reject_each_nonpassing_outcome(self):
        for key in ('fail', 'cancelled', 'skipped', 'todo'):
            with self.subTest(key=key):
                log = self.log.replace(f'# {key} 0', f'# {key} 1')
                self.assertEqual(self.after(PHASE, log, 0)['status'], 'FAIL')

    def test_reject_missing_duplicate_or_malformed_summary(self):
        for log in (self.log.replace('# tests 20', ''), self.log + '\n# pass 20\n',
                    self.log.replace('# pass 20', '# pass twenty')):
            with self.subTest(log=log[-100:]):
                self.assertEqual(self.after(PHASE, log, 0)['status'], 'FAIL')

    def test_wrong_reporter_rejected(self):
        self.assertEqual(self.after(PHASE, 'Ran 20 tests in 0.1s\n\nOK\n', 0)['status'], 'FAIL')

    def test_other_node_and_python_dispatch_unchanged(self):
        for k, n in [('node',39),('overlap_node',17),('admission_node',16),('correction_node',10),
                     ('revision_node',10),('universal_successor_node',10),('revision_native_node',13),('ownership_preflight_node',21)]:
            with self.subTest(phase=k):
                log = self.log.replace('# tests 20', f'# tests {n}').replace('# pass 20', f'# pass {n}')
                self.assertEqual(self.after(k, log, 0), self.before(k, log, 0))
                self.assertEqual(self.after(k, log, 0)['status'], 'PASS')
        log = 'Ran 22 tests in 0.1s\n\nOK\n'
        self.assertEqual(self.after('ownership_release_reference',log,0),self.before('ownership_release_reference',log,0))
        self.assertEqual(self.after('ownership_release_reference',log,0)['status'],'PASS')
        self.assertEqual(self.base.EXPECTED['node'],39)

    def test_composed_node_phase_routing_complete(self):
        tree = ast.parse(self.source['after'])
        dispatcher = next(n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef) and n.name == 'parse_counts')
        route = next(n for n in ast.walk(dispatcher) if isinstance(n, ast.If))
        declared = set(ast.literal_eval(route.test.comparators[0])) | {'node'}
        actual = set()
        for n in ast.walk(tree):
            if (isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == 'phase'
                and len(n.args) == 2 and isinstance(n.args[0], ast.Constant)
                and isinstance(n.args[1], ast.List) and n.args[1].elts
                and isinstance(n.args[1].elts[0], ast.Name) and n.args[1].elts[0].id == 'node'):
                actual.add(n.args[0].value)
        self.assertEqual(actual, declared)

if __name__ == '__main__':
    unittest.main(verbosity=2)
