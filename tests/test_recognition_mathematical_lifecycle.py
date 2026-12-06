"""Run all mathematical routes from durable receipt to actual strict PostgreSQL publication."""

import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("mathematical_lifecycle_adapter",
                                              ROOT / "tests/test_recognition_oracle_alignment.py")
prior = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(prior)
shadow = prior.shadow
WRITER = shadow.WRITER
EXPIRY = "2099-01-01T00:00:00Z"


def compact(value):
    return json.dumps(value, separators=(",", ":"), sort_keys=True)


class MathematicalLifecycle(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        binary = os.environ.get("CPV1_PG_BINDIR")
        cls.node = shutil.which("node")
        if not binary or not cls.node:
            raise unittest.SkipTest("Set CPV1_PG_BINDIR to PostgreSQL 16 binaries and provide Node")
        cls.binary = Path(binary)
        version = subprocess.run([cls.binary / "postgres", "--version"], check=True, capture_output=True, text=True).stdout
        if not version.startswith("postgres (PostgreSQL) 16."):
            raise unittest.SkipTest("Qualification requires PostgreSQL 16")

    def fresh(self, fixture_mode=None):
        directory = Path(self.enterContext(tempfile.TemporaryDirectory(prefix="lts-mathematical-", dir="/tmp")))
        evaluated = json.loads(subprocess.run(
            [self.node, ROOT / "tests/fixtures/recognition-mathematical-lifecycle.mjs", directory / "receipt.sqlite",
             *([fixture_mode] if fixture_mode else [])],
            cwd=ROOT, env=shadow.TOOLS, check=True, capture_output=True, text=True, timeout=20,
        ).stdout)
        path = directory / "postgres"
        path.mkdir(mode=0o700)
        db = self.enterContext(shadow.ShadowDatabase(self.binary, path, strict_semantic=True).running())
        pub = shadow.ShadowPublication(db, prior.digest("strict mathematical lifecycle"), evaluated["actorIds"],
                                       mathematical_policies=evaluated["policies"])
        return pub, evaluated

    def stage(self, pub, write, event, cut, predecessor=None):
        binding = write["binding"]
        pub.record_valuation(write["payload"], write["digest"], predecessor)
        pub.bind_mathematical_effect(write["digest"], binding["decisionDigest"], binding["accountingDigest"],
                                      binding["accountingIssuer"], cut)
        pub.authorize(event, write["digest"], "complete", "clear", EXPIRY, predecessor,
                      evidence_digest=binding["accountingDigest"])
        return pub.apply(event)

    def test_late_general_achievement_cannot_open_another_award_scope(self):
        pub, evaluated = self.fresh("--open")
        receipt = json.loads(evaluated["achievementsWire"])
        proof = next(row for row in evaluated["writes"] if row["name"] == "proof")

        # A substituted signed-scope witness must fail before it can activate the cut.
        entry = receipt["entries"][0]
        entry[1] = prior.digest("independent test substituted achievement")
        mismatched = compact(receipt)
        with self.assertRaises(subprocess.CalledProcessError) as invalid:
            pub.activate_general_mathematical_cut(evaluated["cutWire"], evaluated["cutDigest"],
                                                  mismatched, prior.digest(mismatched))
        self.assertIn("exact normalized mathematical comparison", invalid.exception.stderr)
        generation = pub.activate_general_mathematical_cut(evaluated["cutWire"], evaluated["cutDigest"],
                         evaluated["achievementsWire"], evaluated["achievementsDigest"])
        self.assertGreater(generation, 0)
        self.assertEqual(pub.activate_general_mathematical_cut(evaluated["cutWire"], evaluated["cutDigest"],
                         evaluated["achievementsWire"], evaluated["achievementsDigest"]), generation)
        opening = self.stage(pub, proof, "fixture:general-original", evaluated["cutDigest"])
        self.assertEqual(opening["status"], "hypothetical_recorded")
        self.assertEqual(prior.fetch_projection(pub), {"gh:100": 1000, "gh:200": 1000})

        late = json.loads(subprocess.run(
            [self.node, ROOT / "tests/fixtures/recognition-mathematical-lifecycle.mjs",
             pub.db.path.parent / "late-receipt.sqlite", "--late-overlap"],
            cwd=ROOT, env=shadow.TOOLS, check=True, capture_output=True, text=True, timeout=20,
        ).stdout)
        [overlap] = late["writes"]
        self.assertEqual(late["policies"], evaluated["policies"])
        self.assertNotEqual(proof["workId"], overlap["workId"])
        self.assertEqual(proof["binding"]["achievementDigest"], overlap["binding"]["achievementDigest"])
        self.assertGreater(pub.activate_general_mathematical_cut(late["cutWire"], late["cutDigest"],
                         late["achievementsWire"], late["achievementsDigest"]), generation)
        with self.assertRaises(subprocess.CalledProcessError) as duplicate:
            self.stage(pub, overlap, "fixture:general-overlap", late["cutDigest"])
        self.assertIn("verified mathematical achievement already has an original movement", duplicate.exception.stderr)
        self.assertEqual(len(prior.fetch_journal(pub.db)), 1)
        self.assertEqual(pub.db.psql("-c", "select count(*) from lts_recognition_projection.outbox"), "1")
        self.assertEqual(prior.fetch_projection(pub), {"gh:100": 1000, "gh:200": 1000})

    def test_all_routes_publish_and_only_once_then_append_a_correction(self):
        pub, evaluated = self.fresh()
        cut_wire, cut_digest = evaluated["cutWire"], evaluated["cutDigest"]
        self.assertEqual(pub.activate_mathematical_cut(cut_wire, cut_digest), 1)
        self.assertEqual(pub.activate_mathematical_cut(cut_wire, cut_digest), 1)
        routes = {row["name"]: row for row in evaluated["writes"]}
        self.assertEqual({name: row["amountMinor"] for name, row in routes.items()},
                         {"proof": 2000, "disproof": 2730, "partial": 300, "lemma": 300, "transfer": 300})
        self.assertEqual(len(routes), 5)
        self.assertEqual(len({json.loads(row["payload"])["policyDigest"] for row in routes.values()}), 2)
        openings = {}
        for name, row in routes.items():
            event = "fixture:mathematical-" + name
            result = self.stage(pub, row, event, cut_digest)
            self.assertEqual(result["status"], "hypothetical_recorded")
            self.assertFalse(result["earned"])
            openings[name] = result["movementDigest"]
            replay = pub.apply(event)
            self.assertEqual((replay["status"], replay["movementDigest"]), ("exact_replay", openings[name]))
        self.assertEqual(prior.fetch_projection(pub), {"gh:100": 2815, "gh:200": 2815})
        opening_journal = prior.fetch_journal(pub.db)
        self.assertEqual(len(opening_journal), 5)
        self.assertEqual(pub.db.psql("-c", "select count(*) from lts_recognition_projection.outbox"), "5")

        # Simulate fresh independent identity custody while leaving the exact
        # qualified mathematical decision and the historical policy untouched.
        original = routes["lemma"]
        fresh = json.loads(original["payload"])
        wire = json.loads(cut_wire)
        wire["sourceCutDigest"] = prior.digest("synthetic reviewed correction custody")
        entry = next(item for item in wire["entries"] if json.loads(item["decision"])["workId"] == original["workId"])
        entry.update(identityDigest=prior.digest("verified correction identity"), beneficiaries=["github:100"])
        correction_wire = compact(wire)
        new_cut = prior.digest(correction_wire)
        self.assertEqual(pub.activate_mathematical_cut(correction_wire, new_cut), 2)
        with self.assertRaises(subprocess.CalledProcessError) as retired:
            pub.activate_mathematical_cut(cut_wire, cut_digest)
        self.assertIn("retired mathematical cut", retired.exception.stderr)
        decision = original["binding"]["decisionDigest"]
        fresh["evidenceDigest"] = prior.digest(compact([decision, entry["identityDigest"]]))
        fresh["allocations"] = [{**fresh["allocations"][0], "minor": fresh["amountMinor"]}]
        corrected_payload = compact(fresh)
        corrected_digest = prior.digest(corrected_payload)
        issuer = original["binding"]["accountingIssuer"]
        accounting = {"disposition": "clear", "evidenceDigest": fresh["evidenceDigest"],
                      "policyDigest": fresh["policyDigest"], "purposeId": fresh["purposeId"],
                      "resultDigest": corrected_digest, "scopeDigest": entry["accountingScopeDigest"],
                      "workId": fresh["workId"]}
        corrected = {"payload": corrected_payload, "digest": corrected_digest,
                     "binding": {"decisionDigest": decision, "accountingIssuer": issuer,
                                 "accountingDigest": prior.digest(compact(["lts.automated-fact.v1", issuer, "accounting", accounting]))}}
        self.assertEqual(self.stage(pub, corrected, "fixture:mathematical-lemma-correction", new_cut,
                                    openings["lemma"])["status"], "hypothetical_recorded")
        self.assertEqual(prior.fetch_projection(pub), {"gh:100": 2965, "gh:200": 2665})
        journal = prior.fetch_journal(pub.db)
        self.assertEqual(journal[:5], opening_journal)
        self.assertEqual(journal[-1]["postings"], {"gh:100": 150, "gh:200": -150})

    def test_actual_backup_rebuilds_math_cut_and_rejects_changed_custody(self):
        pub, evaluated = self.fresh()
        pub.activate_mathematical_cut(evaluated["cutWire"], evaluated["cutDigest"])
        row = evaluated["writes"][0]
        self.stage(pub, row, "fixture:mathematical-restored", evaluated["cutDigest"])
        expected = prior.fetch_projection(pub)
        journal = prior.fetch_journal(pub.db)
        checkpoint = pub.db.call("lts_recognition_snapshot_reconciler", WRITER, "strict_restore_checkpoint", ())
        independent_evidence = prior.digest("verified mathematical backup checkpoint")
        directory = Path(self.enterContext(tempfile.TemporaryDirectory(prefix="lts-mathematical-backup-", dir="/tmp")))
        archive = directory / "journal.dump"
        pub.db.invoke("pg_dump", "-h", pub.db.path, "-U", shadow.OWNER, "-Fc", "-f", archive, shadow.DATABASE)
        restored_path = directory / "postgres"
        restored_path.mkdir(mode=0o700)
        restored = self.enterContext(shadow.ShadowDatabase(self.binary, restored_path, strict_semantic=True).running())
        restored.invoke("pg_restore", "-h", restored.path, "-U", shadow.OWNER, "--dbname", "postgres",
                        "--exit-on-error", "--clean", "--if-exists", "--create", archive)
        custodian = "lts_recognition_shadow_custodian"
        quarantined = int(restored.call(custodian, WRITER, "quarantine_strict_restore", (checkpoint, independent_evidence)))
        pub.db = restored
        pub.floor = restored.path / "minimum-publication-epoch"
        pub.save_floor(quarantined)
        self.assertEqual(pub.read("leaderboard", (None, None, None, None, 100))["status"], "unavailable")
        with self.assertRaises(subprocess.CalledProcessError) as refused:
            pub.activate_mathematical_cut(evaluated["cutWire"], evaluated["cutDigest"])
        self.assertIn("quarantined", refused.exception.stderr)
        resumed = json.loads(restored.call(custodian, WRITER, "resume_strict_restore", (independent_evidence,)))
        self.assertEqual(resumed["status"], "resumed")
        pub.epoch, pub.previous = resumed["epoch"], None
        pub.save_floor(pub.epoch)
        self.assertEqual(pub.read("leaderboard", (None, None, None, None, 100))["status"], "unavailable")
        self.assertEqual(prior.fetch_projection(pub), expected)
        self.assertEqual(prior.fetch_journal(restored), journal)
        self.assertEqual(pub.apply("fixture:mathematical-restored")["status"], "exact_replay")

        checkpoint = restored.call("lts_recognition_snapshot_reconciler", WRITER, "strict_restore_checkpoint", ())
        restored.call(custodian, WRITER, "quarantine_strict_restore", (checkpoint, independent_evidence))
        restored.psql("-c", f"update {WRITER}.mathematical_cuts set source_cut_digest = repeat('0',64)")
        refused = json.loads(restored.call(custodian, WRITER, "resume_strict_restore", (independent_evidence,)))
        self.assertEqual(refused["status"], "withdraw_checkpoint_mismatch")

    def test_custody_roles_and_exact_approval_gate_the_math_writer(self):
        pub, evaluated = self.fresh()
        cut_wire, cut_digest = evaluated["cutWire"], evaluated["cutDigest"]
        write = evaluated["writes"][0]
        binding = write["binding"]
        with self.assertRaises(subprocess.CalledProcessError):
            pub.activate_mathematical_cut(cut_wire, prior.digest("different exact bytes"))
        unauthorized_cut = json.loads(cut_wire)
        item = unauthorized_cut["entries"][0]
        decision = json.loads(item["decision"])
        decision["registryDigest"] = prior.digest("unapproved comparison units")
        item["decision"] = compact(decision)
        unauthorized_wire = compact(unauthorized_cut)
        with self.assertRaises(subprocess.CalledProcessError) as registry:
            pub.activate_mathematical_cut(unauthorized_wire, prior.digest(unauthorized_wire))
        self.assertIn("exact approved policy", registry.exception.stderr)
        with self.assertRaises(subprocess.CalledProcessError):
            pub.db.call(f"{WRITER}_scorer", WRITER, "activate_mathematical_cut", (cut_wire, cut_digest))
        with self.assertRaises(subprocess.CalledProcessError) as approval:
            pub.db.call("lts_recognition_shadow_custodian", WRITER, "register_mathematical_policy",
                        (evaluated["policies"][0][0], prior.digest("substituted calibration approval")))
        self.assertIn("approval is immutable", approval.exception.stderr)
        pub.activate_mathematical_cut(cut_wire, cut_digest)
        tampered = json.loads(write["payload"])
        tampered["amountMinor"] += 1
        tampered["allocations"][0]["minor"] += 1
        extra = compact(tampered)
        with self.assertRaises(subprocess.CalledProcessError) as amount:
            pub.record_valuation(extra, prior.digest(extra))
        self.assertIn("verified decision, amount or allocations", amount.exception.stderr)
        pub.record_valuation(write["payload"], write["digest"])
        with self.assertRaises(subprocess.CalledProcessError):
            pub.authorize("fixture:unbound-math", write["digest"], "complete", "clear", EXPIRY,
                          evidence_digest=binding["accountingDigest"])
        with self.assertRaises(subprocess.CalledProcessError) as receipt:
            pub.bind_mathematical_effect(write["digest"], binding["decisionDigest"], prior.digest("changed accounting"),
                                          binding["accountingIssuer"], cut_digest)
        self.assertIn("exact effect, result and scope", receipt.exception.stderr)
        self.assertEqual(prior.fetch_journal(pub.db), [])
        self.assertEqual(pub.db.psql("-c", "select count(*) from lts_recognition_projection.outbox"), "0")


if __name__ == "__main__":
    unittest.main()
