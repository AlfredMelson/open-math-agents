"""Private checker tests. --lean adds local, fixed synthetic sources only. Never pass contributor files."""
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("shield_worker", ROOT / "tools/shield/worker.py")
worker = module_from_spec(spec)
spec.loader.exec_module(worker)
CHECK_LEAN = "--lean" in sys.argv
if CHECK_LEAN:
    sys.argv.remove("--lean")
BASE = "a" * 40
PATH = "proofs/synthetic.lean"
MODULE = "FormalConjectures.Synthetic"
GOAL = "type_of% @Synthetic.target"
GOOD = f"import {MODULE}\n\ntheorem OMA.solution : {GOAL} := by rfl\n"
REDUCTION = f"""import {MODULE}
namespace OMA.R_synthetic_R1
def H1 : Prop := ∀ n : Nat, n + 4 = n + 2 + 2
def H2 : Prop := ∀ n : Nat, n + 2 + 2 = Nat.succ (n + 3)
theorem main : H1 → H2 → {GOAL} := by
  intro a b
  exact Eq.trans (a 3) (b 3)
end OMA.R_synthetic_R1
"""
ACCEPTED = dict(file=PATH, problem="synthetic", verdict="accepted", ok=True, imports=MODULE,
                type="proof", polarity="proof", theorem="OMA.solution", errors=[], target=GOAL,
                reason="kernel accepted; axioms within propext, Classical.choice, Quot.sound")


def catalog(pin):
    return json.dumps({"meta": {"upstreamCommit": pin},
                       "problems": [{"id": "synthetic", "kind": "known",
                                     "module": MODULE, "decl": "Synthetic.target"}]}).encode()


class Decisions(unittest.TestCase):
    def test_guest_requires_effective_constraints(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            for name in ("proc/self", "sys/class/net/lo", "sys/fs/cgroup"):
                (root / name).mkdir(parents=True)
            (root / "proc/self/status").write_text("Uid: 65534 65534\nNoNewPrivs: 1\nSeccomp: 2\nCapEff: 0\n")
            (root / "proc/self/mounts").write_text(
                "overlay / overlay ro,nosuid\ntmpfs /tmp tmpfs rw,nosuid,nodev,noexec\n")
            controls = {"cpu.max": "200000 100000", "pids.max": "128", "memory.max": str(8 * 1024**3),
                        "memory.swap.max": "0"}
            for k, v in controls.items():
                (root / "sys/fs/cgroup" / k).write_text(v)
            self.assertTrue(worker.constrained(root))
            for k, v in controls.items():
                setting = root / "sys/fs/cgroup" / k
                setting.write_text("300000 100000" if k == "cpu.max" else "99999999999")
                self.assertFalse(worker.constrained(root))
                setting.write_text(v)
            (root / "sys/class/net/eth0").mkdir()
            self.assertFalse(worker.constrained(root))

    def test_pins(self):
        data = {"data/catalog.json": catalog("b" * 40), "statements/example.lean": b"v1",
                "reductions/example.R1.lean": b"r1"}
        paths = [PATH, "reductions/synthetic.R1.lean", "proofs/example.lean", "proofs/example.R1.H1.lean"]
        before = list(worker.pins(BASE, paths, data.__getitem__))
        self.assertEqual(before[0][0]["statement"], before[1][0]["statement"])
        self.assertEqual(before[0][0]["proposition"], before[1][0]["proposition"])
        data["statements/example.lean"] = b"v2"
        data["reductions/example.R1.lean"] = b"r2"
        after = list(worker.pins(BASE, paths, data.__getitem__))
        self.assertEqual(before[:2], after[:2])
        for a, b in zip(before[2:], after[2:]):
            self.assertNotEqual(a[0]["statement"], b[0]["statement"])
        data["data/catalog.json"] = catalog("c" * 40)
        self.assertNotEqual(before[0], next(worker.pins(BASE, [PATH], data.__getitem__)))
        for p in ["proofs/../x.lean", "proofs/a.lean\n", "statements/example.lean", "/root", "file"]:
            with self.assertRaises(ValueError):
                list(worker.pins(BASE, [p], data.__getitem__))

    def test_mismatch_and_faults(self):
        def answer(code=0, **changes):
            return worker.classify({**ACCEPTED, **changes}, code, PATH, MODULE, GOAL)
        self.assertEqual(answer(), "verified")
        for field in ACCEPTED:
            self.assertNotEqual(answer(**{field: None}), "verified", field)
        for code in (1, 2, 124, 137, -9):
            self.assertEqual(answer(code), "retry")
        for reason in ("timeout: over 30 minutes", "does not compile (exit 137: killed)",
                       "lint: lint took more than 120 seconds on this file", "checker infrastructure"):
            self.assertEqual(answer(1, verdict="rejected", reason=reason), "retry")
        self.assertEqual(answer(1, verdict="rejected", reason="does not compile",
                                log="deterministic timeout"), "review")
        self.assertEqual(answer(1, verdict="rejected", reason="uses forbidden axioms: synthetic"), "invalid")
        self.assertEqual(answer(1, verdict="rejected", reason="does not compile", log=""), "review")
        self.assertEqual(answer(1, verdict="rejected", reason="does not compile", target="wrong"), "retry")
        path = "reductions/synthetic.R1.lean"
        reduced = {**ACCEPTED, "file": path, "problem": "synthetic.R1", "type": "reduction",
                   "theorem":"OMA.R_synthetic_R1.main", "module":"OMAReductions.R_synthetic_R1", "hypotheses":["a", "b"]}
        self.assertEqual(worker.classify(reduced, 0, path, MODULE, GOAL), "verified")
        for field in ("module", "hypotheses", "polarity"):
            self.assertEqual(worker.classify({**reduced, field:None}, 0, path, MODULE, GOAL), "retry")
        self.assertEqual(answer(skipAxiomsOf=["synthetic"]), "review")


if CHECK_LEAN:
    class SyntheticLean(unittest.TestCase):
        @classmethod
        def setUpClass(cls):
            sandbox = tempfile.TemporaryDirectory()
            cls.addClassCleanup(sandbox.cleanup)
            root = Path(sandbox.name)
            cls.fc, cls.src = root / "fc", root / "oma"
            (cls.fc / ".lake/packages").mkdir(parents=True)
            (cls.fc / "FormalConjectures").mkdir()
            (cls.fc / "FormalConjectures/Synthetic.lean").write_text(
                "import Lean\ntheorem Synthetic.target : 3 + 4 = 7 := by rfl\n")
            (cls.fc / "lakefile.toml").write_text('name = "fixture"\n[[lean_lib]]\nname = "FormalConjectures"\n')
            for d in ("data", "statements", "reductions", "proofs", "content"):
                (cls.src / d).mkdir(parents=True)
            (cls.src / "tools").symlink_to(ROOT / "tools")
            (cls.src / "data/placeholders.json").write_text("{}")
            for repo in [cls.fc, cls.src]:
                run = lambda *args: subprocess.check_output(
                    ["git", "-c", "user.name=Shield Fixture", "-c", "user.email=fixture@example.invalid",
                     "-c", "core.hooksPath=/dev/null", *args], cwd=repo)
                run("init", "--template=", "-q")
                run("add", ".")
                run("commit", "--no-gpg-sign", "-qm", "test fixture")
                revision = run("rev-parse", "HEAD").decode().strip()
                if repo == cls.fc:
                    (cls.src / "data/catalog.json").write_bytes(catalog(revision))
            (cls.src / "BASE").write_text(revision)
            [cls.pin] = json.loads(subprocess.check_output(
                [sys.executable, "-I", worker.__file__, "targets", revision, PATH], cwd=cls.src))

        def verdict(self, content, **changes):
            with tempfile.TemporaryDirectory() as work:
                return worker.verify({**self.pin, "content": content, **changes}, self.src,
                                     self.fc, Path(work), os.environ["PATH"])

        def test_exact_checker(self):
            self.assertEqual(self.verdict(GOOD), "verified")
            self.assertIn(self.verdict(GOOD.replace("rfl", "sorry")), ("review", "invalid"))
            self.assertEqual(self.verdict(GOOD.replace("rfl", "exact True.intro")), "review")
            self.assertEqual(self.verdict(GOOD, statement="0" * 64), "review")
            self.assertEqual(self.verdict(GOOD, proposition="1" * 64), "review")
            self.assertEqual(self.verdict(GOOD, base="2" * 40), "review")
            # No shared writable build or proof file persists.
            self.assertFalse((self.fc / ".lake/build").exists())
            self.assertFalse((self.src / PATH).exists())
            (self.src / PATH).write_text(GOOD)
            self.assertEqual(self.verdict(GOOD), "review")

        def test_reduction(self):
            self.assertEqual(self.verdict(REDUCTION, path="reductions/synthetic.R1.lean"), "verified")


if __name__ == "__main__":
    unittest.main()
