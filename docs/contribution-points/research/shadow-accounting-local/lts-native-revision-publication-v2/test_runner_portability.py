#!/usr/bin/env python3
"""Runner-only regressions. No repository reads, database, network, or browser tests."""
import contextlib
import importlib.util
import io
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
TEMP = tempfile.TemporaryDirectory

@contextlib.contextmanager
def aliased_temp(*args, **kwargs):
    # Equivalent lexical vs resolved path difference to macOS /tmp.
    with TEMP(*args, **kwargs) as actual, TEMP(prefix='lts-alias-test-') as holder:
        alias = Path(holder) / "temp alias ' quoted"
        alias.symlink_to(actual, target_is_directory=True)
        assert alias != alias.resolve()
        yield str(alias)

def load(path=HERE / 'run_revision_native.py'):
    spec = importlib.util.spec_from_file_location('revision_portability_outer', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

class Portability(unittest.TestCase):
    def run_entry(self, args, alias=False, module=None):
        module = module or load()
        path = module.__file__
        with patch.object(sys, 'argv', [path, *args]), patch.object(sys, 'path', sys.path.copy()), patch.dict(sys.modules, clear=False), (patch.object(tempfile, 'TemporaryDirectory', aliased_temp) if alias else contextlib.nullcontext()), contextlib.redirect_stdout(io.StringIO()) as out:
            try:
                code = module.main()
            except SystemExit as exc:
                code = exc.code
        self.assertEqual(code, 0)
        return out.getvalue()

    def check_verify(self, alias=False, module=None):
        report = json.loads(self.run_entry(['--verify-only'], alias, module))
        self.assertEqual(report['status'], 'PASS_PACKAGE_INTEGRITY_ONLY')
        self.assertEqual(sum(report['new_phases'].values()), 24)
        self.assertFalse(report['database_qualified'])
        self.assertFalse(report['universal_writer_activation_qualified'])
        self.assertFalse(report['earned'])

    def test_verify_direct(self):
        self.check_verify()

    def test_verify_aliased(self):
        self.check_verify(True)

    def test_real_delegation_direct(self):
        self.assertIn('--offline-only', self.run_entry(['--help']))

    def test_real_delegation_aliased(self):
        self.assertIn('--offline-only', self.run_entry(['--help'], True))

    def test_relocated_package(self):
        with TEMP() as tmp:
            dest = Path(tmp) / "relocated package ' é"
            shutil.copytree(HERE, dest, ignore=shutil.ignore_patterns('__pycache__', 'revision-native-results-*'))
            module = load(dest / 'run_revision_native.py')
            self.check_verify(True, module)
            self.assertIn('--offline-only', self.run_entry(['--help'], True, module))

    def test_missing_anchor_rejected(self):
        module = load()
        with TEMP() as tmp:
            with self.assertRaisesRegex(ValueError, 'Qualified runner anchor differs'):
                module.extend_runner('not the qualified runner', Path(tmp))

    def test_duplicate_anchor_rejected(self):
        module = load()
        with TEMP() as tmp:
            path = Path(tmp).resolve()
            anchor = f"  for source in (continuous/'additions',HERE/'additions',EXTRA_PACKAGE/'additions',Path({str(path)!r})/'additions'):"
            with self.assertRaisesRegex(ValueError, 'Qualified runner anchor differs'):
                module.extend_runner(anchor + '\n' + anchor, path)

    def test_missing_directory_rejected(self):
        module = load()
        with TEMP() as tmp:
            with self.assertRaises(FileNotFoundError):
                module.extend_runner('', Path(tmp) / 'not-present')

    def test_modified_baseline_rejected_even_with_rewritten_manifest(self):
        with TEMP() as tmp:
            dest = Path(tmp) / 'tampered'
            shutil.copytree(HERE, dest, ignore=shutil.ignore_patterns('__pycache__', 'revision-native-results-*'))
            module = load(dest / 'run_revision_native.py')
            target = dest / 'complete-accounting-baseline.zip'
            with target.open('ab') as stream:
                stream.write(b'changed')
            manifest = dest / 'package-manifest.json'
            data = json.loads(manifest.read_text())
            data['files'][target.name] = module.sha(target)
            manifest.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, 'Qualified Complete Accounting baseline changed'):
                module.verify()

    def test_modified_addition_rejected(self):
        with TEMP() as tmp:
            dest = Path(tmp) / 'tampered'
            shutil.copytree(HERE, dest, ignore=shutil.ignore_patterns('__pycache__', 'revision-native-results-*'))
            module = load(dest / 'run_revision_native.py')
            target = dest / 'additions/scripts/recognition-expansion/revision_publication.py'
            with target.open('ab') as stream:
                stream.write(b'\n# changed\n')
            with self.assertRaisesRegex(ValueError, 'Package integrity mismatch'):
                module.verify()

if __name__ == '__main__':
    unittest.main(verbosity=2)
