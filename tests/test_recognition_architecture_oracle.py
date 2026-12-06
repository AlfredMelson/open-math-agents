"""Independent acceptance fixtures for the proposed contribution-centric architecture."""

from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest


ROOT = Path(__file__).resolve().parents[1]
ORACLE_ENV = "LTS_ACCOUNTING_ORACLE_DIR"
PG_ENV = "CPV1_PG_BINDIR"
AMOUNT = 2000
OLD_VALUE = 1000  # Synthetic old problem amount, which never enters a contribution award rule.
BASE = "ordinary"


def load_module(name, file):
    spec = importlib.util.spec_from_file_location(name, file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class ArchitectureOracle(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = os.environ.get(ORACLE_ENV)
        if not path:
            raise unittest.SkipTest(f"Set {ORACLE_ENV} to the supplied independent oracle package")
        cls.path = Path(path).resolve(strict=True)
        source = json.loads((cls.path / "fixtures.json").read_bytes())
        cls.environment = source["environment"]
        cls.reference = load_module("external_architecture_oracle", cls.path / "accounting_oracle.py")

    def setUp(self):
        self.model = self.reference.Oracle(self.environment)

    def fact(self, name, **changes):
        self.model.env["facts"][name] = {**self.model.env["facts"][BASE], **changes}
        return self.model.env["facts"][name]

    def apply(self, name=BASE, status="committed", *, event=None, model=None):
        target = self.model if model is None else model
        got = target.apply({"op": "award", "fact": name, "actor": "worker", "event": event or name})["status"]
        self.assertEqual(got, status)

    def original(self):
        self.apply()
        original = deepcopy(self.model.log[0])
        self.assertEqual(original["decision"]["amount"], 300)
        return original

    def test_00_original_external_suite_unchanged(self):
        process = subprocess.run([sys.executable, "-B", self.path / "run_fixtures.py"], cwd=self.path,
                                 check=True, capture_output=True, text=True, timeout=15,
                                 env={"PATH": os.defpath, "LC_ALL": "C"})
        result = json.loads(process.stdout[process.stdout.index("{"):])
        self.assertEqual(tuple(result[key] for key in ("fixture_cases_passed", "serial_schedules_passed",
            "allocation_checks_passed", "total_checks")), (73, 28, 32, 133))

    def test_01_collective_value_can_exceed_original_problem_value(self):
        for number in range(12):
            name = f"verified-major-effect-{number}"
            self.fact(name, kind="high", scope=f"same-problem:effect-{number}")
            self.apply(name)
        self.assertEqual(len(self.model.log), 12)
        self.assertEqual(self.model.projection()["balances"], {"gh:100": 12 * AMOUNT})
        self.assertGreater(12 * AMOUNT, OLD_VALUE)

    def test_02_verified_standalone_work_survives_permanent_nonclosure(self):
        # Closure and adoption are provenance here. The synthetic eligibility contract already verified standalone value.
        self.fact("standalone", scope="permanently-unsolved:verified-reusable-lemma", problem_status="unsolved", adopted=False)
        self.apply("standalone")
        self.fact("mere-progress-claim", scope="permanently-unsolved:unverified-partial", eligible=False, adopted=False)
        self.apply("mere-progress-claim", "ineligible")
        self.assertEqual(self.model.projection()["balances"], {"gh:100": 300})

    def test_03_problem_closure_preserves_old_and_allows_later_independent_value(self):
        opening = self.original()
        self.fact("post-closure", scope="target-A:independent-later-result", problem_status="solved", anchor=75)
        self.apply("post-closure")
        self.assertEqual(self.model.log[0], opening)
        self.assertEqual(self.model.projection()["balances"], {"gh:100": 600})

    def test_04_category_aliases_and_falsely_certified_purpose(self):
        self.original()
        self.fact("second-category", category="C07", route="receipt")
        self.apply("second-category", "duplicate_effect")
        unsafe = deepcopy(self.model)
        self.fact("same-value-false-purpose", purpose="new-method", category="C02")
        unsafe.env["facts"]["same-value-false-purpose"] = deepcopy(self.model.env["facts"]["same-value-false-purpose"])
        self.apply("same-value-false-purpose", model=unsafe)
        self.assertEqual(len(unsafe.log), 2, "purpose certification is upstream of the reference journal's uniqueness")
        self.model.env["facts"]["same-value-false-purpose"]["purpose"] = "efficiency"
        self.apply("same-value-false-purpose", "duplicate_effect")
        self.assertEqual(len(self.model.log), 1)

    def test_05_fragmentation_and_withholding_have_no_inferred_standalone_value(self):
        self.original()
        self.fact("artificial-slice", route="ordinary", category="partial")
        self.apply("artificial-slice", "duplicate_effect")
        fragment = self.fact("withheld-completion-fragment", scope="target-A:proposed-gated-fragment", canonical_verified=False)
        self.apply("withheld-completion-fragment", "pending_history_or_canonical")
        mistakenly_certified = deepcopy(self.model)
        mistakenly_certified.env["facts"]["withheld-completion-fragment"] = {**fragment, "canonical_verified": True}
        self.apply("withheld-completion-fragment", model=mistakenly_certified)
        self.assertEqual(len(mistakenly_certified.log), 2, "certified scope labels are an external trust boundary")
        # An actually distinct, certified standalone milestone still qualifies.
        self.fact("genuine-milestone", scope="target-A:verified-standalone-milestone", kind="limited")
        self.apply("genuine-milestone")
        self.assertEqual(self.model.projection()["balances"], {"gh:100": 350})

    def test_06_multiple_distinct_effects_within_one_artifact(self):
        self.fact("lemma", scope="target-A:lemma-with-proven-independence", source="retained-proof:abc")
        self.fact("reduction", scope="target-A:reduction-with-proven-independence", source="retained-proof:abc")
        self.apply("lemma")
        self.apply("reduction")
        self.fact("receipt-replay", scope="target-A:lemma-with-proven-independence", source="retained-proof:abc")
        self.apply("receipt-replay", "duplicate_effect")
        self.assertEqual(len(self.model.log), 2)

    def test_07_completed_proof_preserves_compensated_partial_progress(self):
        opening = self.original()
        self.fact("proof-includes-lemma", source="accepted-proof:1")
        self.apply("proof-includes-lemma", "duplicate_effect")
        self.fact("independent-remaining-argument", scope="target-A:new-completion-effect", kind="major", owners=["owner-200"])
        self.apply("independent-remaining-argument")
        self.assertEqual(self.model.log[0], opening)
        self.assertEqual(self.model.projection()["balances"], {"gh:100": 300, "gh:200": 1000})

    def test_08_alternative_proof_requires_distinct_verified_value(self):
        self.original()
        self.fact("new-paper-same-argument", source="accepted-proof:2")
        self.apply("new-paper-same-argument", "duplicate_effect")
        self.fact("unclassified-alternative", scope="target-A:claimed-new-method", canonical_verified=False)
        self.apply("unclassified-alternative", "pending_history_or_canonical")
        self.fact("validated-alternative-technique", scope="target-A:verified-new-method", owners=["owner-200"])
        self.apply("validated-alternative-technique")
        self.assertEqual(self.model.projection()["balances"], {"gh:100": 300, "gh:200": 300})

    def test_09_reuse_association_does_not_repeat_the_entitlement(self):
        opening = self.original()
        self.fact("new-cross-reference", problems=["target-A", "target-B", "target-C"])
        self.apply("new-cross-reference", "duplicate_effect")
        self.fact("independent-derived-discovery", scope="target-C:new-discovery", owners=["owner-200"])
        self.apply("independent-derived-discovery")
        self.assertEqual(self.model.log[0], opening)
        self.assertEqual(self.model.projection()["balances"], {"gh:100": 300, "gh:200": 300})

    def test_10_stale_or_incomparable_improvement_is_not_an_additional_effect(self):
        self.original()
        # The independent oracle trusts supplied facts. A source authority must establish the actual baseline lineage.
        prior = "artifact-after-first-improvement"
        for name, baseline in (("stale", "artifact-before-first-improvement"), ("increment", prior),
                               ("unrelated-comparison", "unrelated-artifact")):
            comparable = baseline == prior
            self.fact(name, scope=f"target-A:{name}", canonical_verified=comparable)
            self.apply(name, "committed" if comparable else "pending_history_or_canonical")
        self.assertEqual(self.model.projection()["balances"], {"gh:100": 600})

    def test_11_transition_race_requires_complete_and_irreversible_source_authority(self):
        f = self.fact("transition-race", purpose="solution-assistance")
        key = self.reference.effect_key(f)
        # Either interleaving with an unresolved pretransition route keeps recognition pending.
        for first in ("candidate", "legacy"):
            with self.subTest(first=first):
                raced = deepcopy(self.model)
                if first == "candidate":
                    self.apply("transition-race", "pending_cross_writer_fence", model=raced)
                raced.env["legacy"][key] = "reserved"
                self.apply("transition-race", "pending_legacy", event="later", model=raced)
                self.assertEqual(raced.log, [])
        self.model.env["fences"][key] = {"route_complete": True, "exclusive_owner": "cp", "irrevocable": True,
                                         "verified": True, "cut": f["evidence_cut"]}
        self.apply("transition-race")
        self.assertEqual(self.model.projection()["balances"], {"gh:100": 300})

    def test_12_delayed_original_obligation_survives_synthetic_retirement(self):
        # The fixture supplies complete admission membership and positive protected obligations.
        # A quote with no verified commitment contributes no original amount and cannot resolve possible overlap.
        f = self.fact("protected-legacy-obligation")
        key = self.reference.effect_key(f)
        claim = ("receipt-installation:1", 39, key, "fixture:original-legacy-policy")
        cut = {"receipt-installation:1": 40}
        protected = frozenset((claim,))
        for stages in (("verification", "landing"), ("landing", "verification")):
            with self.subTest(stages=stages):
                fresh = deepcopy(self.model)
                fresh.env["legacy"][key] = "reserved" if claim in protected and claim[1] <= cut[claim[0]] else "unknown"
                fresh.now = 160
                for stage in stages:
                    self.apply("protected-legacy-obligation", "pending_legacy", event=f"delayed-{stage}", model=fresh)
                fresh.env["legacy"][key] = "compensated"
                self.apply("protected-legacy-obligation", "blocked_equivalent_compensation", event="delayed-settlement", model=fresh)
                self.apply("protected-legacy-obligation", "blocked_equivalent_compensation", event="recovery-retry", model=fresh)
                self.assertEqual(fresh.log, [])
                self.assertEqual(next(iter(protected))[3], "fixture:original-legacy-policy")
        self.fact("ambiguous-lease-only", scope="target-A:unresolved-possible-obligation")
        lease_key = self.reference.effect_key(self.model.env["facts"]["ambiguous-lease-only"])
        self.model.env["legacy"][lease_key] = "unknown"
        self.apply("ambiguous-lease-only", "pending_legacy")
        self.assertEqual(self.model.log, [])

    def test_13_existing_credit_remains_at_original_amount_and_policy(self):
        protected = {"beneficiary": "gh:100", "earned_minor": 450, "revision": "fixture:original-legacy-policy"}
        baseline = deepcopy(protected)
        self.model.env["legacy"][self.reference.effect_key(self.model.env["facts"][BASE])] = "compensated"
        self.apply(BASE, "blocked_equivalent_compensation")
        self.fact("new-eligible-effect", scope="target-A:late-additional-effect", owners=["owner-200"])
        self.apply("new-eligible-effect")
        self.assertEqual(protected, baseline)
        # A preservation display is a read of historical and new entries, never a settlement event for the import.
        self.assertEqual(self.model.projection()["balances"], {"gh:200": 300})
        self.assertEqual(len(self.model.log), 1)

    def test_14_exceptional_integer_arithmetic_has_no_problem_or_policy_ceiling(self):
        self.fact("exceptional", kind="exceptional", scope="target-A:exceptional-synthetic-impact")
        self.apply("exceptional", "pending_policy")
        for verified_units in (512, 10**32):
            with self.subTest(verified_units=verified_units):
                # Manufactured protocol to exercise unbounded policy semantics, never the proposed valuation rule.
                synthetic = deepcopy(self.model)
                reproducible_minor = 17 * verified_units**2
                synthetic.env["policies"][0]["rates"]["exceptional"] = reproducible_minor
                self.apply("exceptional", model=synthetic)
                self.assertGreater(reproducible_minor, AMOUNT)
                self.assertEqual(synthetic.projection()["balances"], {"gh:100": reproducible_minor})
                self.assertEqual(synthetic.log[0]["decision"]["amount"], 17 * int(str(verified_units)) ** 2)

    def test_15_collaboration_conserves_one_pool_with_verified_identity(self):
        self.fact("joint-three", kind="high", owners=["owner-300", "owner-200", "owner-100", "agent-A"], submitter="gh:999")
        self.apply("joint-three")
        self.fact("joint-alias", kind="high", owners=["agent-B", "owner-200", "owner-300"])
        self.apply("joint-alias", "duplicate_effect")
        self.assertEqual(self.model.projection()["balances"], {"gh:100": 667, "gh:200": 667, "gh:300": 666})
        self.assertEqual(sum(self.model.projection()["balances"].values()), AMOUNT)

    def test_16_global_total_counts_unique_effects_while_problem_views_overlap(self):
        self.original()
        self.fact("follow-on", scope="target-B:independent-follow-on")
        self.apply("follow-on")
        links = [(self.model.log[0]["key"], target) for target in ("target-A", "target-B", "target-B", "target-C")]
        links.append((self.model.log[1]["key"], "target-B"))
        amount_by_effect = {row["key"]: row["decision"]["amount"] for row in self.model.log}
        problem_amounts = {target: sum(amount_by_effect[effect] for effect, associated in set(links) if associated == target)
                           for _, target in links}
        self.assertEqual(problem_amounts, {"target-A": 300, "target-B": 600, "target-C": 300})
        self.assertEqual(sum(self.model.projection()["balances"].values()), 600)
        self.assertGreater(sum(problem_amounts.values()), sum(amount_by_effect.values()))


class ArchitecturePostgres(unittest.TestCase):
    def test_twelve_independent_same_target_effects_and_final_write_controls(self):
        binary = os.environ.get(PG_ENV)
        node = shutil.which("node")
        if not binary or not node:
            self.skipTest(f"Set {PG_ENV} to PostgreSQL 16 binaries and provide Node")
        binary = Path(binary)
        candidate = load_module("prior_architecture_pg_adapter", ROOT / "tests/test_recognition_oracle_alignment.py")
        shadow = candidate.shadow
        pg_version = subprocess.run([binary / "postgres", "--version"], env=shadow.TOOLS, check=True,
                                    capture_output=True, text=True, timeout=5).stdout
        if not pg_version.startswith("postgres (PostgreSQL) 16."):
            self.skipTest("This qualification uses PostgreSQL 16")
        scorer = subprocess.run([node, "--input-type=module", "-e", """
            import {evaluateAutomated, factDigest, sha256} from './lib/recognition/automated/evaluate.mjs';
            import {attestAccounting, benchmark, benchmarkPacket, trust} from './scripts/recognition-automated/synthetic.mjs';
            const scores = Array.from({length: 14}, (_, index) => {
              const facts = {...benchmark(60000 + index * 100, 40000 + index * 100, ['github:100']),
                workId: `fixture:independent-effect-${index}`, targetId: 'fixture:same-open-problem',
                baselineArtifactSha256: sha256(`independent-baseline-${index}`),
                candidateArtifactSha256: sha256(`independent-candidate-${index}`)};
              const packet = attestAccounting(benchmarkPacket(facts));
              const result = evaluateAutomated(packet, trust);
              return {result, payload: JSON.stringify(result.valuation), accountingDigest: factDigest(packet.accounting),
                      target: facts.targetId, candidate: facts.candidateArtifactSha256, baseline: facts.baselineArtifactSha256};
            });
            console.log(JSON.stringify(scores));
        """], cwd=ROOT, env=shadow.TOOLS, check=True, capture_output=True, text=True, timeout=10)
        wires = json.loads(scorer.stdout)
        self.assertEqual(len({wire["target"] for wire in wires}), 1)
        for field in ("candidate", "baseline"):
            self.assertEqual(len({wire[field] for wire in wires}), len(wires))
        for wire in wires:
            self.assertEqual(wire["result"]["status"], "hypothetical")
            self.assertEqual(wire["result"]["valuation"]["amountMinor"], AMOUNT)
        with tempfile.TemporaryDirectory(prefix="lts-architecture-pg-", dir="/tmp") as scratch:
            with shadow.ShadowDatabase(binary, scratch).running() as db:
                self.assertEqual(db.psql("-c", "show listen_addresses"), "")
                pub = shadow.ShadowPublication(db, candidate.digest("architecture synthetic same-target cohort"), ["github:100"])
                for index, wire in enumerate(wires[:11]):
                    event = f"fixture:verified-effect-{index}"
                    candidate.stage(pub, wire, event)
                    self.assertEqual(pub.apply(event)["status"], "hypothetical_recorded")
                expected_event = "fixture:verified-effect-11"
                candidate.stage(pub, wires[11], expected_event)
                locked = subprocess.Popen([db.binary / "psql", "-XqAt", "-h", db.path, "-U", shadow.OWNER,
                                           "-d", shadow.DATABASE, "-v", "ON_ERROR_STOP=1"], env=shadow.TOOLS,
                                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
                try:
                    locked.stdin.write(f"begin; set local role {shadow.WRITER}_runner; set local {shadow.WRITER}.mode='shadow'; "
                                       f"select {shadow.WRITER}.apply_shadow({shadow.quote(expected_event)});\n")
                    locked.stdin.flush()
                    first = json.loads(locked.stdout.readline())
                    self.assertEqual(first["status"], "hypothetical_recorded")
                    self.assertEqual(len(candidate.fetch_journal(db)), 11)
                    with ThreadPoolExecutor(max_workers=1) as clients:
                        waiter = clients.submit(pub.apply, expected_event)
                        try:
                            until = time.monotonic() + 2
                            while time.monotonic() < until:
                                waiting = db.psql("-c", "select exists(select from pg_stat_activity where wait_event='advisory' "
                                                  "and query like '%apply_shadow%fixture:verified-effect-11%')")
                                if waiting == "t":
                                    break
                                time.sleep(.025)
                            else:
                                self.fail("The competing delivery never waited on the first writer's lock")
                        finally:
                            locked.stdin.write("commit;\n")
                            locked.stdin.flush()
                        ack = waiter.result(timeout=3)
                        self.assertEqual(ack["status"], "exact_replay")
                        self.assertEqual(ack["movementDigest"], first["movementDigest"])
                finally:
                    locked.communicate("\\q\n", timeout=3)
                self.assertEqual(pub.apply("fixture:unknown-authorization")["status"], "authorization_missing")
                candidate.stage(pub, wires[12], "fixture:expired-authorization", expires=candidate.PAST)
                self.assertEqual(pub.apply("fixture:expired-authorization")["status"], "authorization_stale")
                candidate.stage(pub, wires[13], "fixture:revoked-authorization")
                db.call("lts_recognition_shadow_custodian", "lts_recognition_shadow_control", "revoke_authorization",
                        ("fixture:revoked-authorization", candidate.digest("synthetic custody withdrawal")))
                with self.assertRaises(subprocess.CalledProcessError) as revoked:
                    pub.apply("fixture:revoked-authorization")
                self.assertIn("recognition shadow authorization was revoked", revoked.exception.stderr)
                journal = candidate.fetch_journal(db)
                self.assertEqual(len(journal), 12)
                self.assertEqual(len({row["work"] for row in journal}), 12)
                self.assertEqual(db.psql("-c", "select count(*) from lts_recognition_projection.outbox"), "12")
                self.assertEqual(candidate.fetch_projection(pub), {"gh:100": 12 * AMOUNT})
                self.assertEqual(pub.previous["member_count"], 12)
                self.assertEqual(db.psql("-c", "select count(*) from contribution_points_v1.events"), "0")


if __name__ == "__main__":
    unittest.main()
