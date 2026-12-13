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


DISPROOF = f"import {MODULE}\n\ntheorem OMA.disproof : ¬ (type_of% @Synthetic.negative) := by decide\n"
STATEMENT = """import Mathlib
namespace OMA.S_extra
theorem main : 3 + 4 = 7 := by sorry
end OMA.S_extra
"""
MERGED = "import OMAStatements.S_extra\ntheorem OMA.solution : type_of% @OMA.S_extra.main := by rfl\n"
STEP = ("import OMAReductions.R_synthetic_R2\n"
        "theorem OMA.solution : OMA.R_synthetic_R2.H1 := by intro n; rfl\n")
VALUE = f"""import {MODULE}
def OMA.answer : Nat := 7
theorem OMA.solution : Synthetic.placeholder = OMA.answer → type_of% @Synthetic.value := by
  intro h
  exact h
"""


def catalog(pin):
    entries = [("synthetic", "target"), ("negative", "negative"), ("replacement", "target"),
               ("value", "value"), ("Erdos142.erdos_142", "value")]
    return json.dumps({"meta": {"upstreamCommit": pin},
                       "problems": [{"id": name, "kind": "known",
                                     "module": MODULE, "decl": "Synthetic." + decl}
                                    for name, decl in entries]}).encode()


def synthetic(fc, src):
    """Fixed test project only. 'Mathlib' below is a one-line import stub."""
    (fc / ".lake/packages").mkdir(parents=True)
    (fc / "FormalConjectures").mkdir()
    (fc / "FormalConjectures/Synthetic.lean").write_text(
        "import Lean\ntheorem Synthetic.target : 3 + 4 = 7 := by rfl\n"
        "theorem Synthetic.negative : 3 + 4 = 8 := by sorry\n"
        "def Synthetic.placeholder : Nat := by sorry\n"
        "theorem Synthetic.value : Synthetic.placeholder = 7 := by sorry\n")
    (fc / "Mathlib.lean").write_text("import Lean\n")
    (fc / "lakefile.toml").write_text('name = "fixture"\n[[lean_lib]]\nname = "FormalConjectures"\n'
                                       '[[lean_lib]]\nname = "Mathlib"\n'
                                       '[[lean_lib]]\nname = "OMAStatements"\n'
                                       '[[lean_lib]]\nname = "OMAReductions"\n')
    for d in ("data", "statements", "reductions", "proofs", "content"):
        (src / d).mkdir(parents=True, exist_ok=True)
    (src / "data/placeholders.json").write_text(json.dumps(
        {x: ["Synthetic.placeholder"] for x in ("value", "Erdos142.erdos_142")}))
    (src / "data/extra.json").write_text('{"problems":[{"id":"extra"}]}')
    (src / "proofs/replacement.lean").write_text(
        GOOD.replace("by rfl", "by\n  have helper : 3 + 4 = 7 := by rfl\n  exact helper"))
    for source, rel, text in [("reductions/synthetic.R2", "OMAReductions/R_synthetic_R2",
                               REDUCTION.replace("_R1", "_R2")),
                              ("statements/extra", "OMAStatements/S_extra", STATEMENT)]:
        path = fc / (rel + ".lean")
        path.parent.mkdir()
        path.write_text(text)
        (src / (source + ".lean")).write_text(text)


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
            (root / "sys/fs/cgroup/memory.swap.max").write_text("max")
            (root / "sys/fs/cgroup/memory.swap.current").write_text("0")
            (root / "proc/swaps").write_text("Filename Type Size Used Priority\n")
            (root / "proc/meminfo").write_text("SwapTotal:          0 kB\n")
            self.assertTrue(worker.constrained(root))
            (root / "proc/meminfo").write_text("SwapTotal:          1 kB\n")
            self.assertFalse(worker.constrained(root))
            (root / "sys/fs/cgroup/memory.swap.max").write_text("0")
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
            synthetic(cls.fc, cls.src)
            (cls.src / "tools").mkdir()
            for name in ("lint.py", "oma_stage.lean", "oma_guard.lean", "oma_audit.lean",
                         "prooflen.py", "large_proofs.txt", "check.sh", "step-disproofs-enabled"):
                if (ROOT / "tools" / name).is_file():
                    shutil.copy2(ROOT / "tools" / name, cls.src / "tools" / name)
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
            subprocess.run(["lake", "build", MODULE, "Mathlib", "OMAStatements.S_extra", "OMAReductions.R_synthetic_R2"], cwd=cls.fc, check=True)
            (cls.src / "BASE").write_text(revision)
            [cls.pin] = json.loads(subprocess.check_output(
                [sys.executable, "-I", worker.__file__, "targets", revision, PATH], cwd=cls.src))

        def verdict(self, content, *, export=False, proof=None, **changes):
            with tempfile.TemporaryDirectory() as work:
                path = changes.get("path", PATH)
                pin, _, _ = next(worker.pins(self.pin["base"], [path], lambda f: (self.src / f).read_bytes()))
                return worker.verify({**pin, "content": content, **changes}, self.src,
                                     self.fc, Path(work), os.environ["PATH"], export=export, proof=proof)

        def test_exact_checker(self):
            certificate = self.verdict(GOOD, export=True)
            self.assertIsInstance(certificate, bytes)
            self.assertEqual(self.verdict(GOOD, proof=certificate), "verified")
            self.assertEqual(self.verdict(GOOD, proof=b"[]"), "review")
            # A trusted target's own proof is never an acceptable certificate.
            altered = json.loads(certificate)
            altered[-1][-1] = ["c", [[[], "Synthetic"], "target"], []]
            self.assertEqual(self.verdict(GOOD, proof=json.dumps(altered).encode()), "review")
            self.assertEqual(self.verdict(GOOD, proof=certificate.replace(b'"target"', b'"missing"')
                                          .replace(b'"refl"', b'"missing"')), "review")
            self.assertIn(self.verdict(GOOD.replace("rfl", "sorry")), ("review", "invalid"))
            self.assertEqual(self.verdict(GOOD.replace("rfl", "exact True.intro")), "review")
            self.assertEqual(self.verdict(GOOD, statement="0" * 64), "review")
            self.assertEqual(self.verdict(GOOD, proposition="1" * 64), "review")
            self.assertEqual(self.verdict(GOOD, base="2" * 40), "review")
            # No shared writable build or proof file persists.
            self.assertFalse((self.fc / "ShieldExport.lean").exists())
            self.assertFalse((self.src / PATH).exists())
            replacement = "proofs/replacement.lean"
            self.assertEqual(self.verdict((self.src / replacement).read_text(), path=replacement), "review")
            self.assertEqual(self.verdict(GOOD, path=replacement, proof=certificate), "review")
            self.assertEqual(self.verdict(GOOD, path=replacement, export=True), certificate)
            # Even a complete proof of a different catalogue target must fail.
            self.assertEqual(self.verdict(DISPROOF, path="proofs/negative.lean", proof=certificate), "review")

        def test_disproof_and_merged_dependencies(self):
            for path, source in [("proofs/negative.lean", DISPROOF), ("proofs/extra.lean", MERGED),
                                 ("proofs/synthetic.R2.H1.lean", STEP)]:
                with self.subTest(path=path):
                    certificate = self.verdict(source, path=path, export=True)
                    self.assertIsInstance(certificate, bytes)
                    self.assertEqual(self.verdict(source, path=path, proof=certificate), "verified")
            path = "proofs/synthetic.R2.H1.lean"
            source = self.fc / "OMAReductions/R_synthetic_R2.lean"
            old = source.read_bytes()
            try:
                source.write_bytes(old + b"-- unexpected source drift")
                self.assertEqual(self.verdict(STEP, path=path, proof=b"[]"), "retry")
            finally:
                source.write_bytes(old)

        def test_manual_exceptions(self):
            for path, content, status in [("statements/extra.lean", STATEMENT, "accepted"),
                                          ("statements/extra.lean", STATEMENT.replace("3 + 4 = 7", "True"), "rejected"),
                                          ("proofs/value.lean", VALUE, "accepted"),
                                          ("proofs/Erdos142.erdos_142.lean", VALUE, "rejected")]:
                with self.subTest(path=path, status=status):
                    with tempfile.TemporaryDirectory() as work:
                        fc, src = Path(work) / "fc", Path(work) / "src"
                        shutil.copytree(self.fc, fc, symlinks=True)
                        shutil.copytree(self.src, src, symlinks=True)
                        (src / path).write_text(content)
                        run = subprocess.run(["bash", "tools/check.sh", path, "verdict.json"], cwd=src,
                                             env={"HOME": work, "PATH": os.environ["PATH"], "OMA_FC": str(fc)},
                                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=120)
                        answer = json.loads((src / "verdict.json").read_text())
                        self.assertEqual((run.returncode, answer["verdict"]), (int(status != "accepted"), status),
                                         answer.get("reason"))
                    if path.startswith("proofs/"):
                        self.assertEqual(self.verdict(content, path=path), "review")

        def test_reduction(self):
            path = "reductions/synthetic.R1.lean"
            certificate = self.verdict(REDUCTION, path=path, export=True)
            self.assertIsInstance(certificate, bytes)
            self.assertEqual(self.verdict(REDUCTION, path=path, proof=certificate), "review")
            changed = REDUCTION.replace("n + 2 + 2", "n + 1 + 3")
            self.assertEqual(self.verdict(changed, path=path, proof=certificate), "review")


if __name__ == "__main__":
    unittest.main()
