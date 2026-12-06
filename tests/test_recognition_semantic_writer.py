"""Qualify the strict E02 gate on the actual disposable PostgreSQL shadow writer."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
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
SPEC = importlib.util.spec_from_file_location("semantic_writer_prior_adapter", ROOT / "tests/test_recognition_oracle_alignment.py")
prior = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(prior)
shadow = prior.shadow
WRITER = shadow.WRITER
Q = shadow.quote
UNTIL = "2099-01-01T00:00:00Z"
ACTORS = ("github:100", "github:200", "github:300")
FIELDS = ("baselineArtifactSha256", "candidateArtifactSha256", "workloadSha256", "toolchainSha256", "protocolSha256")


def expected_work(body):
    joined = "\n".join(["lts.e02-effect.v1", *(body[key] for key in FIELDS)])
    return "e02:" + hashlib.sha256(joined.encode("utf-8")).hexdigest()


class SemanticWriter(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        binary = os.environ.get("CPV1_PG_BINDIR")
        node = shutil.which("node")
        if not binary or not node:
            raise unittest.SkipTest("Set CPV1_PG_BINDIR to PostgreSQL 16 binaries and provide Node")
        cls.binary = Path(binary)
        version = subprocess.run([cls.binary / "postgres", "--version"], capture_output=True, check=True, text=True).stdout
        if not version.startswith("postgres (PostgreSQL) 16."):
            raise unittest.SkipTest("Qualification requires PostgreSQL 16")
        scored = subprocess.run([node, "--input-type=module", "-e", """
            import {evaluateAutomated, factDigest, sha256} from './lib/recognition/automated/evaluate.mjs';
            import {attestAccounting, benchmark, benchmarkPacket, signFixture, trust} from './scripts/recognition-automated/synthetic.mjs';
            function wire(phase, actors, suffix, relabel=false) {
              const end = suffix === 'nonadjacent' ? phase + 2 : phase + 1;
              const facts = {...benchmark(phase ? 4800 : 6000, phase ? 3600 : 4800, actors), targetId:'fixture:one-target',
                baselineArtifactSha256:sha256(`strict-artifact-${phase}`), candidateArtifactSha256:sha256(`strict-artifact-${end}`)};
              if (suffix === 'different-context') facts.workloadSha256 = sha256('alternate reproducible matched workload');
              facts.measurements = facts.measurements.map((run, index) => ({...run, runId:`fixture:${suffix}-${index}`,
                baselineWorkloadSha256:facts.workloadSha256, candidateWorkloadSha256:facts.workloadSha256}));
              const {baselineArtifactSha256, candidateArtifactSha256, workloadSha256, toolchainSha256, protocolSha256} = facts;
              facts.workId = relabel ? 'fixture:unsupported-alias' : 'e02:' + sha256(['lts.e02-effect.v1',
                baselineArtifactSha256, candidateArtifactSha256, workloadSha256, toolchainSha256, protocolSha256].join('\\n'));
              const packet = attestAccounting(benchmarkPacket(facts));
              packet.accounting = signFixture('accounting', {...packet.accounting.body, scopeDigest:sha256(suffix === 'other-scope' ? 'different-evidence-census' : `scope-edge-${phase}`)});
              const result = evaluateAutomated(packet, trust);
              return {payload: JSON.stringify(result.valuation), result, source: facts, sourceDigest: factDigest(packet.source),
                identityDigest: factDigest(packet.identity), accountingDigest: factDigest(packet.accounting),
                scopeDigest: packet.accounting.body.scopeDigest, accountingIssuer: packet.accounting.issuer};
            }
            console.log(JSON.stringify({first: wire(0, ['github:100','github:200'], 'first'),
              second: wire(1, ['github:300'], 'second'), duplicate: wire(0, ['github:100','github:200'], 'duplicate'),
              first_solo: wire(0, ['github:100'], 'first-solo'), second_solo: wire(1, ['github:100'], 'second-solo'),
              relabeled: wire(0, ['github:100','github:200'], 'relabeled',true),
              alternate_context: wire(0, ['github:100','github:200'], 'different-context'),
              correction: wire(0, ['github:200'], 'corrected'),
              wrong_scope: wire(0, ['github:100','github:200'], 'other-scope'),
              nonadjacent: wire(0, ['github:100','github:200'], 'nonadjacent'),
              outside_uint64: wire(0, ['github:18446744073709551616'], 'out-of-range'),
              zero_padded: wire(0, ['github:0100'], 'identity-alias') }));
        """], cwd=ROOT, env=shadow.TOOLS, capture_output=True, check=True, text=True, timeout=10)
        cls.wires = json.loads(scored.stdout)

    def frontier(self, cut, source="first"):
        wire = json.dumps(["lts.e02-release-frontier.v1", "fixture:independent-custodian", {
            "cutDigest": prior.digest(cut), "targetId": "fixture:one-target", "purposeId": "e02:checking-efficiency",
            **self.context(source),
            "releases": [prior.digest(f"strict-artifact-{index}") for index in range(3)],
            "accountingScopes": [prior.digest(f"scope-edge-{index}") for index in range(2)],
        }], sort_keys=True, separators=(",", ":"), ensure_ascii=False)
        return prior.digest(wire), wire

    def setUp(self):
        scratch = tempfile.TemporaryDirectory(prefix="lts-strict-pg-", dir="/tmp")
        self.addCleanup(scratch.cleanup)
        running = shadow.ShadowDatabase(self.binary, scratch.name, strict_semantic=True).running()
        self.db = running.__enter__()
        self.addCleanup(running.__exit__, None, None, None)
        self.original, self.original_wire = self.frontier("strict fixture frontier one")
        self.rotated, self.rotated_wire = self.frontier("strict fixture frontier two")
        self.pub = shadow.ShadowPublication(self.db, prior.digest("strict test manifest"), ACTORS,
                                            semantic_frontier_digest=self.original,
                                            semantic_frontier_wire=self.original_wire)

    def context(self, name):
        return {field: self.wires[name]["source"][field] for field in FIELDS[2:]}

    def value(self, name):
        return self.wires[name]["result"]["resultDigest"]

    def record(self, name, predecessor=None):
        return self.pub.record_valuation(self.wires[name]["payload"], self.value(name), predecessor)

    def binding(self, name, **overrides):
        wire = self.wires[name]
        pins = dict(source_body=wire["source"], source_digest=wire["sourceDigest"], identity_digest=wire["identityDigest"],
                    accounting_digest=wire["accountingDigest"], scope_digest=wire["scopeDigest"],
                    accounting_issuer=wire["accountingIssuer"], frontier_digest=self.original)
        return self.pub.bind_effect(self.value(name), **(pins | overrides))

    def authorize(self, name, event, predecessor=None, *, expiry=UNTIL, evidence_digest=None):
        return self.pub.authorize(event, self.value(name), "complete", "clear", expiry, predecessor,
                                  evidence_digest=evidence_digest or self.wires[name]["accountingDigest"])

    def stage(self, name, event, predecessor=None):
        wire = self.wires[name]
        recorded = self.record(name, predecessor)
        self.assertEqual(recorded["status"], "valuation_recorded")
        bound = self.binding(name)
        self.assertEqual(bound, {"status": "semantic_binding_recorded", "workId": expected_work(wire["source"]),
                                 "valuationDigest": self.value(name), "earned": False})
        self.assertEqual(self.authorize(name, event, predecessor)["status"], "authorization_recorded")

    def strict_checkpoint(self):
        return json.loads(self.db.call("lts_recognition_snapshot_reconciler", WRITER, "strict_restore_checkpoint", ()))

    def snapshot_backup(self):
        path = self.db.path / "checkpoint.dump"
        self.db.invoke("pg_dump", "--format=custom", "--file", path, "--host", self.db.path,
                       "--username", shadow.OWNER, shadow.DATABASE)
        return path

    def restore_backup(self, path):
        # The cluster is an empty or test-seeded private Unix-socket cluster owned by this test.
        args = ("--host", self.db.path, "--username", shadow.OWNER, shadow.DATABASE)
        self.db.invoke("dropdb", *args)
        self.db.invoke("createdb", *args)
        self.db.invoke("pg_restore", "--exit-on-error", "--host", self.db.path, "--username", shadow.OWNER,
                       "--dbname", shadow.DATABASE, path)

    def quarantine(self, checkpoint):
        shadow_mode = "lts_recognition_shadow_custodian"
        wire = json.dumps(checkpoint) if checkpoint is not None else None
        epoch = int(self.db.call(shadow_mode, WRITER, "quarantine_strict_restore", (wire, self.pub.authority)))
        if checkpoint:
            self.assertGreater(epoch, checkpoint["epoch"])
        self.assertEqual(self.pub.read("leaderboard", (None, None, None, None, 10))["status"], "unavailable")
        with self.assertRaises(subprocess.CalledProcessError) as denial:
            self.pub.apply("fixture:restore-original")
        self.assertIn("permission denied for function apply_shadow", denial.exception.stderr)
        with self.assertRaises(subprocess.CalledProcessError) as publish_denial:
            self.pub.control("advance_epoch", (self.pub.scope, epoch + 1, self.pub.authority))
        self.assertIn("permission denied for function advance_epoch", publish_denial.exception.stderr)
        return epoch

    def resume(self):
        return json.loads(self.db.call("lts_recognition_shadow_custodian", WRITER,
                                       "resume_strict_restore", (self.pub.authority,)))

    def open_for_restore(self, name="first_solo"):
        self.stage(name, "fixture:restore-original")
        return self.pub.apply("fixture:restore-original")

    def compare_restore_case(self, fixture_prefix, outcomes):
        location = os.environ.get("LTS_ACCOUNTING_ORACLE_DIR")
        if not location:
            return  # Local database regressions still execute. The oracle comparison is optional.
        oracle = subprocess.run([sys.executable, "-B", "-c", """
import json
import sys
sys.path.insert(0, sys.argv[1])
from run_fixtures import SPEC, run
case = next(row for row in SPEC['cases'] if row['id'].startswith(sys.argv[2] + '-'))
print(json.dumps(run(case, capture=True)))
""", location, fixture_prefix], env=shadow.TOOLS, text=True, capture_output=True, check=True, timeout=10)
        reference = json.loads(oracle.stdout)
        self.assertEqual(outcomes, [row["status"] for row in reference["outcomes"]])
        journal = prior.fetch_journal(self.db)
        self.assertEqual(len(journal), reference["event_count"])
        balances = {}
        for movement in journal:
            for principal, change in movement["postings"].items():
                balances[principal] = balances.get(principal, 0) + change
        self.assertEqual(balances, reference["balances"])
        accounting = ("amount", "allocation", "postings")
        self.assertEqual([{key: row[key] for key in accounting} for row in journal],
                         [{key: row[key] for key in accounting} for row in reference["journal"]])
        print(f"Strict restore differential executed: {reference['id']}", file=sys.stderr)

    def test_strict_restore_behind_independent_checkpoint_holds_write_and_read(self):
        backup = self.snapshot_backup()
        self.assertEqual(self.open_for_restore()["status"], "hypothetical_recorded")
        newer = self.strict_checkpoint()
        self.assertEqual(newer["movementCount"], 1)
        self.restore_backup(backup)
        self.quarantine(newer)
        status = self.resume()["status"]
        self.assertEqual(status, "withdraw_restored_behind_anchor")
        self.compare_restore_case("R04", ["committed", "blocked_recovery", status, "blocked_recovery"])
        self.assertEqual(prior.fetch_journal(self.db), [])
        with self.assertRaises(subprocess.CalledProcessError) as denial:
            self.db.call("lts_recognition_shadow_custodian", WRITER, "quarantine_strict_restore",
                         (None, self.pub.authority))
        self.assertIn("cannot substitute its independent checkpoint", denial.exception.stderr)
        self.quarantine(newer)

    def test_verified_strict_restore_replays_original_and_rebuilds_publication(self):
        opening = self.open_for_restore()
        self.assertEqual(prior.fetch_projection(self.pub), {"gh:100": 300})
        checkpoint = self.strict_checkpoint()
        original_journal = prior.fetch_journal(self.db)
        self.restore_backup(self.snapshot_backup())
        quarantined = self.quarantine(checkpoint)
        resumed = self.resume()
        self.assertEqual(resumed["status"], "resumed")
        self.assertGreater(resumed["epoch"], quarantined)
        self.assertEqual(self.pub.read("leaderboard", (None, None, None, None, 10))["status"], "unavailable")
        self.assertEqual(self.pub.apply("fixture:restore-original"),
                         {"status": "exact_replay", "movementDigest": opening["movementDigest"], "earned": False})
        self.assertEqual(prior.fetch_journal(self.db), original_journal)
        self.pub.epoch = resumed["epoch"]
        self.pub.previous = None
        self.pub.save_floor(resumed["epoch"])
        self.assertEqual(prior.fetch_projection(self.pub), {"gh:100": 300})
        self.compare_restore_case("R05", ["committed", "blocked_recovery", "match", "duplicate_delivery"])

    def test_strict_restore_quarantines_missing_checkpoint_or_unanchored_tail(self):
        old = self.strict_checkpoint()
        backup = self.snapshot_backup()
        for expected, disposition in ((None, "withdraw_missing_anchor"), (old, "withdraw_unanchored_tail")):
            with self.subTest(disposition=disposition):
                self.assertEqual(self.open_for_restore()["status"], "hypothetical_recorded")
                self.quarantine(expected)
                status = self.resume()["status"]
                self.assertEqual(status, disposition)
                self.assertEqual(len(prior.fetch_journal(self.db)), 1)
                self.compare_restore_case("R06" if expected is None else "R07", ["committed", status])
                self.restore_backup(backup)

    def test_strict_restore_rejects_equally_valued_fork(self):
        backup = self.snapshot_backup()
        first = self.open_for_restore()
        checkpoint = self.strict_checkpoint()
        self.restore_backup(backup)
        second = self.open_for_restore("second_solo")
        self.assertNotEqual(first["movementDigest"], second["movementDigest"])
        # Both legitimate journal branches would yield the same amount to the same person.
        self.assertEqual(prior.fetch_projection(self.pub), {"gh:100": 300})
        self.assertEqual(self.strict_checkpoint()["movementCount"], checkpoint["movementCount"])
        self.quarantine(checkpoint)
        status = self.resume()["status"]
        self.assertEqual(status, "withdraw_fork")
        self.compare_restore_case("R10", ["committed", status])

    def test_strict_writer_and_local_legacy_route_cannot_both_open_exact_pair(self):
        def legacy_pool(name, event):
            work = Q(expected_work(self.wires[name]["source"]))
            purpose = Q("e02:checking-efficiency")
            return self.db.psql("-c",
                "insert into contribution_points_v1.events(id,work_id,basis,kind,command,acknowledgment) "
                f"values ({Q(event)},{work},{purpose},'prepare','{{}}','{{}}'); "
                f"insert into contribution_points_v1.pools values ({work},{purpose},{Q(event)},500);")
        self.stage("first", "fixture:strict-overlap")
        legacy_pool("first", "fixture:legacy-opening")
        self.assertEqual(self.pub.apply("fixture:strict-overlap")["status"], "legacy_overlap")
        self.stage("second", "fixture:strict-opening")
        self.assertEqual(self.pub.apply("fixture:strict-opening")["status"], "hypothetical_recorded")
        with self.assertRaises(subprocess.CalledProcessError) as denial:
            legacy_pool("second", "fixture:legacy-overlap")
        self.assertIn("canonical pool is already reserved", denial.exception.stderr)
        self.assertEqual(len(prior.fetch_journal(self.db)), 1)
        self.assertEqual(self.db.psql("-c", "select count(*) from contribution_points_v1.pools"), "1")

    def test_strict_two_adjacent_effects_collaboration_duplicate_and_correction(self):
        self.adjacent_effects_and_correction()

    @unittest.skipUnless(os.environ.get("LTS_ACCOUNTING_ORACLE_DIR"), "Set the retained independent oracle location")
    def test_independent_oracle_matches_movements_allocations_and_reconciled_balances(self):
        self.compare_independent_accounting(os.environ["LTS_ACCOUNTING_ORACLE_DIR"], self.adjacent_effects_and_correction())

    def adjacent_effects_and_correction(self):
        opening_body, next_body = [self.wires[key]["source"] for key in ("first", "second")]
        self.assertEqual(opening_body["candidateArtifactSha256"], next_body["baselineArtifactSha256"])
        self.assertNotEqual(expected_work(opening_body), expected_work(next_body))
        self.stage("first", "fixture:opening")
        opening = self.pub.apply("fixture:opening")
        self.assertEqual(opening["status"], "hypothetical_recorded")
        self.assertEqual(self.binding("first")["status"], "exact_replay")
        self.assertEqual(self.pub.apply("fixture:opening")["status"], "exact_replay")
        self.stage("second", "fixture:second-effect")
        self.assertEqual(self.pub.apply("fixture:second-effect")["status"], "hypothetical_recorded")
        self.stage("duplicate", "fixture:restated-effect")
        self.assertEqual(self.pub.apply("fixture:restated-effect"), {
            "status": "duplicate_effect", "movementDigest": opening["movementDigest"], "earned": False,
        })
        self.assertEqual(prior.fetch_projection(self.pub), {"gh:100": 150, "gh:200": 150, "gh:300": 300})
        self.assertEqual(self.pub.previous["member_count"], 2)
        initial = prior.fetch_journal(self.db)
        self.assertEqual({row["work"] for row in initial}, {expected_work(opening_body), expected_work(next_body)})
        self.stage("correction", "fixture:correct-joint-entitlement", opening["movementDigest"])
        self.assertEqual(self.pub.apply("fixture:correct-joint-entitlement")["status"], "hypothetical_recorded")
        self.assertEqual(prior.fetch_projection(self.pub), {"gh:200": 300, "gh:300": 300})
        closing = prior.fetch_journal(self.db)
        self.assertEqual(closing[:2], initial)
        self.assertEqual(closing[2]["postings"], {"gh:100": -150, "gh:200": 150})
        self.assertEqual(self.pub.previous["member_count"], 3)
        self.assertEqual(self.pub.apply("fixture:restated-effect")["status"], "movement_conflict")
        self.assertEqual(prior.fetch_journal(self.db), closing)
        return closing

    def test_expired_revoked_and_retired_frontier_aliases_do_not_report_duplicate(self):
        self.stage("first", "fixture:original-for-alias")
        self.assertEqual(self.pub.apply("fixture:original-for-alias")["status"], "hypothetical_recorded")
        self.record("duplicate")
        self.binding("duplicate")
        self.authorize("duplicate", "fixture:expired-alias", expiry="2001-01-01T00:00:00Z")
        self.assertEqual(self.pub.apply("fixture:expired-alias")["status"], "authorization_stale")
        self.authorize("duplicate", "fixture:revoked-alias")
        self.db.call("lts_recognition_shadow_custodian", "lts_recognition_shadow_control", "revoke_authorization",
                     ("fixture:revoked-alias", prior.digest("verified revocation of inactive alias")))
        self.assertEqual(self.pub.apply("fixture:revoked-alias")["status"], "authorization_stale")
        self.authorize("duplicate", "fixture:retired-frontier-alias")
        self.pub.activate_semantic_frontier(self.rotated, self.rotated_wire)
        with self.assertRaises(subprocess.CalledProcessError) as retired:
            self.pub.apply("fixture:retired-frontier-alias")
        self.assertIn("exact semantic binding for the active frontier is required", retired.exception.stderr)
        self.assertEqual(len(prior.fetch_journal(self.db)), 1)
        self.assertEqual(self.db.psql("-c", "select count(*) from lts_recognition_projection.outbox"), "1")

    def compare_independent_accounting(self, location, actual):
        root = Path(location)
        spec = importlib.util.spec_from_file_location("strict_e02_independent_oracle", root / "accounting_oracle.py")
        independent = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(independent)
        supplied = json.loads((root / "fixtures.json").read_bytes())["environment"]
        model = independent.Oracle(supplied)
        facts = model.env["facts"]
        first = {**facts["ordinary"], "scope": "target:source-certified-transition-A-B", "owners": ["owner-100", "owner-200"]}
        facts.update({"opening": first, "second": {**first, "scope": "target:source-certified-transition-B-C", "owners": ["owner-300"]},
                      "restatement": {**first, "route": "batch"},
                      "correction": {**first, "owners": ["owner-200"], "action": "correct", "corrects": 1}})
        oracle_disposition = []
        for fact, event in (("opening", "fixture:opening"), ("second", "fixture:second-effect"),
                            ("restatement", "fixture:restated-effect")):
            oracle_disposition.append(model.apply({"op": "award", "fact": fact, "actor": "worker", "event": event})["status"])
        oracle_disposition.append(model.apply({"op": "correct", "fact": "correction", "actor": "corrector",
                                               "event": "fixture:correct-joint-entitlement", "expected_revision": 1})["status"])
        self.assertEqual(oracle_disposition, ["committed", "committed", "duplicate_effect", "committed"])
        expected = [{"event": row["event"], "amount": row["decision"]["amount"], "allocation": row["decision"]["allocation"],
                     "postings": row["postings"]} for row in model.log]
        self.assertEqual([{key: row[key] for key in ("event", "amount", "allocation", "postings")} for row in actual], expected)
        self.assertEqual(prior.fetch_projection(self.pub), model.projection()["balances"])

    def test_installation_refuses_implicit_adoption_of_unqualified_shadow_history(self):
        with tempfile.TemporaryDirectory(prefix="lts-old-shadow-", dir="/tmp") as scratch:
            with shadow.ShadowDatabase(self.binary, scratch).running() as older:
                publication = shadow.ShadowPublication(older, prior.digest("older fixture journal"), ACTORS)
                prior.stage(publication, self.wires["first"], "fixture:unqualified-history")
                self.assertEqual(publication.apply("fixture:unqualified-history")["status"], "hypothetical_recorded")
                before = prior.fetch_journal(older)
                with self.assertRaises(subprocess.CalledProcessError) as migration:
                    older.psql("-c", f"set {WRITER}.mode='shadow'", "-f",
                               ROOT / "supabase/pending-review/038_recognition_semantic_writer_shadow.sql")
                self.assertIn("requires a fresh disposable journal", migration.exception.stderr)
                self.assertEqual(prior.fetch_journal(older), before)
                self.assertEqual(older.psql("-c", f"select to_regclass('{WRITER}.semantic_origins')"), "")

    def test_role_ownership_unbound_and_mismatched_custody_stay_closed(self):
        self.record("first")
        with self.assertRaises(subprocess.CalledProcessError) as no_binding:
            self.authorize("first", "fixture:unbound")
        self.assertIn("exact semantic binding for the active frontier is required", no_binding.exception.stderr)
        self.assertEqual(self.pub.apply("fixture:unbound")["status"], "authorization_missing")
        for overrides, reason in (
            ({"source_body": self.wires["second"]["source"]}, "canonical E02 effect"),
            ({"source_digest": prior.digest("another source")}, "source and identity digests"),
            ({"scope_digest": prior.digest("wrong accounting scope")}, "exact effect, result and scope"),
            ({"accounting_issuer": "fixture:wrong-issuer"}, "exact effect, result and scope"),
            ({"frontier_digest": self.rotated}, "active custody frontier"),
        ):
            with self.subTest(reason=reason), self.assertRaises(subprocess.CalledProcessError) as malformed:
                self.binding("first", **overrides)
            self.assertIn(reason, malformed.exception.stderr)
        with self.assertRaises(subprocess.CalledProcessError) as delegate:
            self.db.call(f"{WRITER}_accounting", WRITER, "bind_semantic_effect", tuple("x" for _ in range(12)))
        self.assertIn("permission denied", delegate.exception.stderr)
        with self.assertRaises(subprocess.CalledProcessError) as binder_issuer:
            self.db.call(f"{WRITER}_semantic", WRITER, "activate_verified_semantic_frontier",
                         (self.rotated, self.pub.policy_digest, self.rotated_wire))
        self.assertIn("permission denied", binder_issuer.exception.stderr)
        self.record("relabeled")
        with self.assertRaises(subprocess.CalledProcessError) as relabeled:
            self.binding("relabeled")
        self.assertIn("canonical E02 effect", relabeled.exception.stderr)
        self.binding("first")
        with self.assertRaises(subprocess.CalledProcessError) as wrong_accounting:
            self.authorize("first", "fixture:wrong-accounting", evidence_digest=prior.digest("nonmatching accounting bytes"))
        self.assertIn("exact semantic binding", wrong_accounting.exception.stderr)
        self.assertEqual(prior.fetch_journal(self.db), [])

    def test_binding_requires_the_custodian_pinned_adjacent_transition_and_scope(self):
        for name in ("wrong_scope", "nonadjacent"):
            with self.subTest(name=name):
                self.record(name)
                with self.assertRaises(subprocess.CalledProcessError) as unpinned:
                    self.binding(name)
                self.assertIn("semantic_binding_requires_verified_edge", unpinned.exception.stderr)
        with self.assertRaises(subprocess.CalledProcessError) as bypass:
            self.db.call("lts_recognition_shadow_custodian", WRITER, "activate_semantic_frontier",
                         (self.rotated, self.pub.policy_digest, *self.context("first").values()))
        self.assertIn("permission denied", bypass.exception.stderr)
        self.assertEqual(self.pub.activate_semantic_frontier(self.original, self.original_wire), 1)
        self.assertEqual(self.db.psql("-c", f"select count(*) from {WRITER}.semantic_frontier_edges"), "2")
        self.stage("first", "fixture:same-work-valid-scope")
        self.assertEqual(self.pub.apply("fixture:same-work-valid-scope")["status"], "competing_valuations")
        self.stage("second", "fixture:pinned-adjacent")
        accepted = self.pub.apply("fixture:pinned-adjacent")
        self.assertEqual(accepted["status"], "hypothetical_recorded")
        self.assertEqual([row["work"] for row in prior.fetch_journal(self.db)], [expected_work(self.wires["second"]["source"])])

    def test_strict_writer_requires_numeric_canonical_beneficiary_accounts(self):
        for name in ("zero_padded", "outside_uint64"):
            with self.subTest(name=name):
                wire = self.wires[name]
                # Compatibility recording accepts generic IDs. Strict movement requires canonical source identities.
                self.pub.write("scorer", "record_valuation", (wire["payload"], self.value(name), None))
                with self.assertRaises(subprocess.CalledProcessError) as invalid:
                    self.binding(name)
                self.assertIn("canonical GitHub account IDs", invalid.exception.stderr)
        self.assertEqual(prior.fetch_journal(self.db), [])

    def test_fixed_frontier_context_and_retained_transition_prevent_cross_context_second_origin(self):
        first = self.wires["first"]["source"]
        another = self.wires["alternate_context"]["source"]
        self.assertNotEqual(expected_work(first), expected_work(another))
        self.assertEqual(tuple(first[key] for key in FIELDS[:2]), tuple(another[key] for key in FIELDS[:2]))
        self.record("alternate_context")
        with self.assertRaises(subprocess.CalledProcessError) as wrong_context:
            self.binding("alternate_context")
        self.assertIn("active frontier comparison context", wrong_context.exception.stderr)
        rotated, different_context = self.frontier("strict fixture alternate context", "alternate_context")
        with self.assertRaises(subprocess.CalledProcessError) as changed:
            self.pub.activate_semantic_frontier(self.original, different_context)
        self.assertIn("frontier wire does not match the independently verified digest", changed.exception.stderr)
        self.stage("first", "fixture:artifact-first-context")
        self.assertEqual(self.pub.apply("fixture:artifact-first-context")["status"], "hypothetical_recorded")
        self.assertEqual(self.pub.activate_semantic_frontier(rotated, different_context), 2)
        self.assertEqual(self.binding("alternate_context", frontier_digest=rotated)["status"], "semantic_binding_recorded")
        self.assertEqual(self.authorize("alternate_context", "fixture:artifact-second-context")["status"], "authorization_recorded")
        with self.assertRaises(subprocess.CalledProcessError) as duplicate:
            self.pub.apply("fixture:artifact-second-context")
        self.assertIn("artifact transition already has an original movement", duplicate.exception.stderr)
        self.assertEqual(len(prior.fetch_journal(self.db)), 1)
        self.assertEqual(self.db.psql("-c", "select count(*) from lts_recognition_projection.outbox"), "1")
        self.assertEqual(self.db.psql("-c", f"select count(*) from {WRITER}.semantic_origins"), "1")
        self.assertEqual(prior.fetch_projection(self.pub), {"gh:100": 150, "gh:200": 150})

    def test_final_write_rechecks_active_frontier_after_competing_custodian_commit(self):
        self.stage("first", "fixture:old-frontier-at-final-write")
        locker = subprocess.Popen([self.db.binary / "psql", "-XqAt", "-h", self.db.path, "-U", shadow.OWNER,
            "-d", shadow.DATABASE, "-v", "ON_ERROR_STOP=1"], env=shadow.TOOLS, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        try:
            arguments = ",".join(map(Q, (self.rotated, self.pub.policy_digest, self.rotated_wire)))
            locker.stdin.write(f"begin; set local role lts_recognition_shadow_custodian; set local {WRITER}.mode='shadow'; "
                               f"select {WRITER}.activate_verified_semantic_frontier({arguments});\n")
            locker.stdin.flush()
            self.assertEqual(locker.stdout.readline().strip(), "2")
            with ThreadPoolExecutor(max_workers=1) as pool:
                result = pool.submit(self.pub.apply, "fixture:old-frontier-at-final-write")
                try:
                    deadline = time.monotonic() + 2
                    while time.monotonic() < deadline:
                        if self.db.psql("-c", "select exists(select from pg_stat_activity where wait_event='advisory' "
                                        "and query like '%apply_shadow%fixture:old-frontier-at-final-write%')") == "t":
                            break
                        time.sleep(.025)
                    else:
                        self.fail("Runner never reached the final frontier gate")
                finally:
                    locker.stdin.write("commit;\n")
                    locker.stdin.flush()
                with self.assertRaises(subprocess.CalledProcessError) as stale:
                    result.result(timeout=3)
                self.assertIn("exact semantic binding for the active frontier is required", stale.exception.stderr)
        finally:
            locker.communicate("\\q\n", timeout=3)
        with self.assertRaises(subprocess.CalledProcessError) as rebound:
            self.binding("first", frontier_digest=self.rotated)
        self.assertIn("different immutable inputs", rebound.exception.stderr)
        with self.assertRaises(subprocess.CalledProcessError) as retired:
            self.pub.activate_semantic_frontier(self.original, self.original_wire)
        self.assertIn("retired semantic frontier cannot become active again", retired.exception.stderr)
        self.assertEqual(prior.fetch_journal(self.db), [])
        self.assertEqual(self.db.psql("-c", "select count(*) from lts_recognition_projection.outbox"), "0")


if __name__ == "__main__":
    unittest.main()
