"""Reconcile mixed-policy and correction cases on the actual strict writer."""

import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("strict_policy_compatibility_adapter",
                                              ROOT / "tests/test_recognition_oracle_alignment.py")
prior = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(prior)
shadow = prior.shadow
WRITER = shadow.WRITER
ORACLE = os.environ.get("LTS_ACCOUNTING_ORACLE_DIR")
CONTEXT_FIELDS = ("workloadSha256", "toolchainSha256", "protocolSha256")
EXAMPLE_FACT = {"owners": ["owner-100"], "work": "work-1", "scope": "target-a:example",
                "kind": "standard", "verified": True, "eligible": True, "ownership_complete": True}
OUTCOMES = {"hypothetical_recorded": "committed", "movement_conflict": "conflict_effect"}


def exact_json(value, *, sort_keys=False):
    return json.dumps(value, separators=(",", ":"), sort_keys=sort_keys)


def frontier(label, ordered):
    source = ordered[0]["source"]
    scopes = [wire["scopeDigest"] for wire in ordered]
    releases = [source["baselineArtifactSha256"], *(wire["source"]["candidateArtifactSha256"] for wire in ordered)]
    assert [wire["source"]["baselineArtifactSha256"] for wire in ordered] == releases[:-1]
    wire = exact_json(["lts.e02-release-frontier.v1", "fixture:independent-custodian", {
        "cutDigest": prior.digest(label), "targetId": source["targetId"], "purposeId": source["purposeId"],
        **{field: source[field] for field in CONTEXT_FIELDS}, "releases": releases, "accountingScopes": scopes,
    }], sort_keys=True)
    return prior.digest(wire), wire


def fictional_policy(directory, revision, rate):
    # This is the oracle's deliberately fictional schedule, for isolated SQL tests only.
    policy = json.loads(shadow.POLICY_PATH.read_bytes())
    policy["policyRevision"] = revision.lower()
    policy["bands"]["substantive"] = rate
    path = Path(directory) / "oracle-fixture-policy.json"
    path.write_text(exact_json(policy))
    return path, prior.digest(path.read_text())


def use_fixture_policy(wire, revision, digest, amount):
    # Adapt fixture facts to exact SQL bytes without reading the oracle's expected outcomes.
    # The supported deterministic evaluator still uses only its retained sealed policy.
    facts = json.loads(wire["payload"])
    facts.update(policyDigest=digest, policyRevision=revision.lower(), amountMinor=amount)
    facts["allocations"][0]["minor"] = amount
    payload = exact_json(facts)
    result_digest = prior.digest(payload)
    accounting = {"disposition": "clear", "evidenceDigest": facts["evidenceDigest"], "policyDigest": digest,
                  "purposeId": facts["purposeId"], "resultDigest": result_digest, "scopeDigest": wire["scopeDigest"],
                  "workId": facts["workId"]}
    accounting_digest = prior.digest(exact_json(["lts.automated-fact.v1", wire["accountingIssuer"],
                                                 "accounting", accounting], sort_keys=True))
    return {**wire, "payload": payload, "result": {"valuation": facts, "resultDigest": result_digest},
            "accountingDigest": accounting_digest}


def oracle_case(case_id):
    spec = importlib.util.spec_from_file_location("strict_publication_independent_cases", Path(ORACLE) / "run_fixtures.py")
    module = importlib.util.module_from_spec(spec)
    sys.path.insert(0, ORACLE)
    try:
        spec.loader.exec_module(module)
        case = next(case for case in module.SPEC["cases"] if case["id"].startswith(case_id + "-"))
        return module.SPEC["environment"], case, module.run(case, capture=True)
    finally:
        sys.path.remove(ORACLE)


class StrictPolicyPublication(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        binary = os.environ.get("CPV1_PG_BINDIR")
        if not binary or not shutil.which("node"):
            raise unittest.SkipTest("Set CPV1_PG_BINDIR to PostgreSQL 16 binaries and provide Node")
        cls.binary = Path(binary)
        version = subprocess.run([cls.binary / "postgres", "--version"], check=True, capture_output=True, text=True).stdout
        if not version.startswith("postgres (PostgreSQL) 16."):
            raise unittest.SkipTest("Qualification requires PostgreSQL 16")
        cls.wires = prior.fixture_wire({
            "cumulative-a": EXAMPLE_FACT, "cumulative-b": EXAMPLE_FACT, "ordinary": EXAMPLE_FACT,
            "revalue": {**EXAMPLE_FACT, "kind": "limited"},
        }, {"owner-100": {"principal": "gh:100"}}, strict=True)

    def publication(self, directory, ordered, *, policies=()):
        private = Path(directory) / "postgres"
        private.mkdir(mode=0o700)
        db = self.enterContext(shadow.ShadowDatabase(self.binary, private, strict_semantic=True).running())
        digest, wire = frontier("opening in this fixture", ordered)
        pub = shadow.ShadowPublication(db, prior.digest("strict policy publication acceptance"), ("github:100",),
                                       semantic_frontier_digest=digest, semantic_frontier_wire=wire,
                                       additional_policy_paths=policies)
        return pub, digest

    def apply(self, pub, wire, event, frontier_digest, predecessor=None):
        prior.stage(pub, {**wire, "frontierDigest": frontier_digest}, event, predecessor)
        return pub.apply(event)

    def compare_journal(self, actual, reference, work_map, policy_map):
        exported = [{**{key: row[key] for key in ("event", "amount", "allocation", "postings")},
                     "work": work_map[row["work"]], "policy": policy_map[row["policyRevision"]],
                     "operation": "correct" if row["predecessor"] else "award"} for row in actual]
        expected = [{**{key: row[key] for key in ("event", "amount", "allocation", "postings", "policy", "operation")},
                     "work": row["effect"][0]} for row in reference["journal"]]
        self.assertEqual(exported, expected)
        self.assertEqual(len(actual), reference["event_count"])

    @unittest.skipUnless(ORACLE, "Set LTS_ACCOUNTING_ORACLE_DIR for the independent H03 comparison")
    def test_strict_h03_mixed_policy_publication_and_exact_no_reaward(self):
        env, case, reference = oracle_case("H03")
        fictional = env["policies"][1]
        directory = self.enterContext(tempfile.TemporaryDirectory(prefix="lts-strict-h03-", dir="/tmp"))
        path, digest = fictional_policy(directory, fictional["version"], fictional["rates"]["standard"])
        opening, next_release = (self.wires[key] for key in ("cumulative-a", "cumulative-b"))
        pub, first_digest = self.publication(directory, [opening, next_release], policies=[path])
        first_value = opening["result"]["valuation"]
        observed = [{"step": 1, "status": OUTCOMES[self.apply(pub, opening, case["steps"][0]["command"]["event"],
                                                             first_digest)["status"]]}]
        self.assertEqual(prior.fetch_projection(pub), {"gh:100": 300})
        base = pub.previous
        first_journal = prior.fetch_journal(pub.db)
        new_digest, new_wire = frontier("second explicitly approved custody frontier", [opening, next_release])
        self.assertEqual(pub.activate_semantic_frontier(new_digest, new_wire, policy_digest=digest), 2)
        for step, wire in ((3, opening), (4, next_release)):
            event = case["steps"][step - 1]["command"]["event"]
            value = use_fixture_policy(wire, fictional["version"], digest, fictional["rates"]["standard"])
            response = self.apply(pub, value, event, new_digest)
            observed.append({"step": step, "status": OUTCOMES[response["status"]]})
        self.assertEqual(observed, reference["outcomes"])
        self.assertEqual(prior.fetch_projection(pub), reference["balances"])
        self.assertEqual((pub.previous["base_generation"], pub.previous["new_count"], pub.previous["member_count"]),
                         (base["generation"], 1, 2))
        independently_sealed = prior.digest("\n".join(("lts-publication-policy-set-v1", pub.policy_digest,
                                                      *sorted([pub.policy_digest, digest]))))
        self.assertEqual(pub.previous["policy_set_digest"], independently_sealed)
        self.assertEqual(pub.previous["policy_set_digest"], base["policy_set_digest"])
        journal = prior.fetch_journal(pub.db)
        self.assertEqual(journal[:1], first_journal)
        self.compare_journal(journal, reference, {first_value["workId"]: "work-1",
            next_release["result"]["valuation"]["workId"]: "new-policy-work"},
            {first_value["policyRevision"]: env["policies"][0]["version"],
             fictional["version"].lower(): fictional["version"]})
        profile = pub.read("beneficiary_profile", ("github:100", None, None, None, 100))
        self.assertEqual(profile["totalMinor"], 650)
        self.assertEqual([row["delta_minor"] for row in profile["items"]], [350, 300])
        self.restore_mixed_cut(directory, pub, journal, reference["balances"])

    def restore_mixed_cut(self, directory, pub, journal, balances):
        # Keep the independent checkpoint outside both PostgreSQL directories.
        accepted_set = pub.previous["policy_set_digest"]
        checkpoint = pub.db.call("lts_recognition_snapshot_reconciler", WRITER, "strict_restore_checkpoint", ())
        independent_evidence = prior.digest("verified mixed cut checkpoint")
        old_epoch = pub.epoch
        archive = Path(directory) / "mixed-journal.dump"
        pub.db.invoke("pg_dump", "-h", pub.db.path, "-U", shadow.OWNER, "-Fc", "-f", archive, shadow.DATABASE)

        restored_path = Path(directory) / "restored"
        restored_path.mkdir(mode=0o700)
        restored = self.enterContext(shadow.ShadowDatabase(self.binary, restored_path, strict_semantic=True).running())
        restored.invoke("pg_restore", "-h", restored.path, "-U", shadow.OWNER, "--dbname", "postgres",
                        "--exit-on-error", "--clean", "--if-exists", "--create", archive)
        quarantined = int(restored.call("lts_recognition_shadow_custodian", WRITER, "quarantine_strict_restore",
                                        (checkpoint, independent_evidence)))
        self.assertGreater(quarantined, old_epoch)
        pub.db = restored
        pub.floor = restored.path / "minimum-publication-epoch"
        pub.save_floor(quarantined)
        self.assertEqual(pub.read("leaderboard", (None, None, None, None, 100))["status"], "unavailable")
        resumed = json.loads(restored.call("lts_recognition_shadow_custodian", WRITER, "resume_strict_restore",
                                           (independent_evidence,)))
        self.assertEqual(resumed["status"], "resumed")
        self.assertFalse(resumed["earned"])
        self.assertGreater(resumed["epoch"], quarantined)
        pub.epoch, pub.previous = resumed["epoch"], None
        pub.save_floor(pub.epoch)
        self.assertEqual(pub.read("leaderboard", (None, None, None, None, 100))["status"], "unavailable")
        self.assertEqual(prior.fetch_projection(pub), balances)
        self.assertEqual(pub.previous["policy_set_digest"], accepted_set)
        self.assertIsNone(pub.previous["base_generation"])
        self.assertEqual(pub.previous["member_count"], 2)
        self.assertEqual(prior.fetch_journal(pub.db), journal)

    @unittest.skipUnless(ORACLE, "Set LTS_ACCOUNTING_ORACLE_DIR for the independent A12 comparison")
    def test_strict_a12_deterministic_revaluation_preserves_original_policy(self):
        env, case, reference = oracle_case("A12")
        directory = self.enterContext(tempfile.TemporaryDirectory(prefix="lts-strict-a12-", dir="/tmp"))
        opening, revised = (self.wires[key] for key in ("ordinary", "revalue"))
        pub, frontier_digest = self.publication(directory, [opening])
        first = self.apply(pub, opening, case["steps"][0]["command"]["event"], frontier_digest)
        self.assertEqual(prior.fetch_projection(pub), {"gh:100": 300})
        initial = prior.fetch_journal(pub.db)
        corrected = self.apply(pub, revised, case["steps"][1]["command"]["event"], frontier_digest, first["movementDigest"])
        self.assertEqual([{"step": step, "status": OUTCOMES[result["status"]]} for step, result in
                          enumerate((first, corrected), start=1)], reference["outcomes"])
        self.assertEqual(prior.fetch_projection(pub), reference["balances"])
        closing = prior.fetch_journal(pub.db)
        self.assertEqual(closing[:1], initial)
        value = opening["result"]["valuation"]
        self.compare_journal(closing, reference, {value["workId"]: "work-1"},
                             {value["policyRevision"]: env["policies"][0]["version"]})

    def test_policy_set_cannot_change_after_preparation_and_cannot_be_forged_by_builder(self):
        directory = self.enterContext(tempfile.TemporaryDirectory(prefix="lts-strict-policy-pin-", dir="/tmp"))
        path, digest = fictional_policy(directory, "fixture-authorization-control", 350)
        pub, _ = self.publication(directory, [self.wires["ordinary"]], policies=[path])
        args = (pub.epoch, pub.scope, pub.policy_digest, exact_json([digest, pub.policy_digest]), pub.authority)
        with self.assertRaises(subprocess.CalledProcessError) as forbidden:
            pub.db.call("lts_recognition_snapshot_builder", shadow.DELTA, "pin_publication_policies", args)
        self.assertIn("permission denied", forbidden.exception.stderr)
        seal = pub.control("pin_publication_policies", args)
        self.assertTrue(pub.renew())
        self.assertEqual(pub.previous["policy_set_digest"], seal)
        with self.assertRaises(subprocess.CalledProcessError) as mutation:
            pub.control("pin_publication_policies", (*args[:-1], prior.digest("different authority")))
        self.assertIn("immutable", mutation.exception.stderr)
        forged = {**pub.previous, "policy_set_digest": prior.digest("altered policy set")}
        with self.assertRaisesRegex(ValueError, "unauthorized publication policy set"):
            shadow.reconciler.verify(forged, None, [], [], pub.policies)

    def test_registered_but_unlisted_policy_holds_refresh_without_changing_visible_cut(self):
        directory = self.enterContext(tempfile.TemporaryDirectory(prefix="lts-unlisted-policy-", dir="/tmp"))
        opening, next_release = (self.wires[key] for key in ("cumulative-a", "cumulative-b"))
        approved_path, _ = fictional_policy(directory, "fixture-approved-revision", 350)
        pub, first_digest = self.publication(directory, [opening, next_release], policies=[approved_path])
        self.assertEqual(self.apply(pub, opening, "fixture:opening", first_digest)["status"], "hypothetical_recorded")
        self.assertEqual(prior.fetch_projection(pub), {"gh:100": 300})
        base = pub.previous

        # A registered writer policy and valid semantic frontier still do not authorize a published cut.
        revision, rate = "fixture-unlisted-revision", 375
        _, digest = fictional_policy(directory, revision, rate)
        value = opening["result"]["valuation"]
        fields = (value["policyId"], revision, digest, value["ruleId"], "substantive", rate)
        pub.db.psql("-c", f"insert into {WRITER}.policies values ({','.join(map(shadow.quote, fields))})")
        newer, next_wire = frontier("unlisted but structurally valid policy", [opening, next_release])
        with self.assertRaisesRegex(ValueError, "outside the publication scope"):
            pub.activate_semantic_frontier(newer, next_wire, policy_digest=digest)
        pub.db.call("lts_recognition_shadow_custodian", WRITER, "activate_verified_semantic_frontier",
                    (newer, digest, next_wire))
        unlisted = use_fixture_policy(next_release, revision, digest, rate)
        self.assertEqual(self.apply(pub, unlisted, "fixture:unlisted-movement", newer)["status"], "hypothetical_recorded")
        self.assertEqual(pub.project()["projected"], 1)
        self.assertFalse(pub.renew())
        visible = pub.read("leaderboard", (None, None, None, None, 100))
        self.assertEqual(visible["generation"], base["generation"])
        self.assertEqual(visible["items"], [{"beneficiary_id": "github:100", "amount_minor": 300}])


if __name__ == "__main__":
    unittest.main()
