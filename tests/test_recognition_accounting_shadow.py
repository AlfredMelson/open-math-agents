"""Exercise the signed E02 to immutable local SQL path on a fresh PostgreSQL 16 cluster."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
import unittest


ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("shadow_publication", ROOT / "scripts/recognition-accounting/shadow_publication.py")
shadow = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(shadow)
AUTHORIZE_UNTIL = "2099-01-01T00:00:00Z"
ACTORS = ("fixture:a", "fixture:b", "fixture:c")
Q = shadow.quote


def digest(value):
    return hashlib.sha256(value.encode()).hexdigest()


class ShadowAccounting(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        binary = os.environ.get("CPV1_PG_BINDIR")
        node = shutil.which("node")
        if not binary or not node:
            raise unittest.SkipTest("Set CPV1_PG_BINDIR to PostgreSQL 16 binaries and provide Node")
        cls.pg_bin = Path(binary)
        version = subprocess.run([cls.pg_bin / "postgres", "--version"], capture_output=True, check=True, text=True).stdout
        if not version.startswith("postgres (PostgreSQL) 16."):
            raise unittest.SkipTest("Qualification requires PostgreSQL 16")
        # Compute the expected wire with independently signed source, identity and accounting facts.
        fixture = subprocess.run([node, "--input-type=module", "-e", """
            import {evaluateAutomated, factDigest} from './lib/recognition/automated/evaluate.mjs';
            import {attestAccounting, benchmark, benchmarkPacket, trust} from './scripts/recognition-automated/synthetic.mjs';
            const score = (name, baseline, candidate, actors, disposition='clear') => {
              const facts = {...benchmark(baseline, candidate, actors), workId: `fixture:${name}`};
              const packet = attestAccounting(benchmarkPacket(facts), disposition);
              const result = evaluateAutomated(packet, trust);
              return {...result, payload: JSON.stringify(result.valuation), accountingDigest: factDigest(packet.accounting)};
            };
            console.log(JSON.stringify({
              initial: score('ordinary', 6000, 4800, ['fixture:a']),
              major: score('major', 60000, 40000, ['fixture:c']),
              held: score('major', 60000, 40000, ['fixture:c'], 'incomplete'),
              correction: score('ordinary', 20000, 15000, ['fixture:c', 'fixture:a', 'fixture:b']),
              conflict: score('ordinary', 1000, 900, ['fixture:a']),
            }));
        """], cwd=ROOT, env=shadow.TOOLS, capture_output=True, check=True, text=True, timeout=10)
        cls.cases = json.loads(fixture.stdout)

    def setUp(self):
        scratch = tempfile.TemporaryDirectory(prefix="lts-acct-", dir="/tmp")
        self.addCleanup(scratch.cleanup)
        running = shadow.ShadowDatabase(self.pg_bin, Path(scratch.name)).running()
        self.db = running.__enter__()
        self.addCleanup(running.__exit__, None, None, None)
        self.pub = shadow.ShadowPublication(self.db, digest("signed fixture cohort"), ACTORS)

    def record(self, name, predecessor=None):
        record = self.cases[name]
        return self.pub.record_valuation(record["payload"], record["resultDigest"], predecessor)

    def authorize(self, name, event, coverage="complete", overlap="clear", *, deadline=AUTHORIZE_UNTIL, predecessor=None):
        record = self.cases[name]
        return self.pub.authorize(event, record["resultDigest"], coverage, overlap, deadline, predecessor,
                                  evidence_digest=record["accountingDigest"])

    def move(self, name, event, *, predecessor=None):
        self.assertEqual(self.record(name, predecessor)["status"], "valuation_recorded")
        self.assertEqual(self.authorize(name, event, predecessor=predecessor)["status"], "authorization_recorded")
        result = self.pub.apply(event)
        self.assertEqual(result["status"], "hypothetical_recorded")
        return result["movementDigest"]

    def leaderboard(self, epoch=None, generation=None, after_minor=None, after_id=None, page=20):
        return self.pub.read("leaderboard", (epoch, generation, after_minor, after_id, page))

    def projection(self, expected):
        result = self.pub.project()
        self.assertEqual(result["status"], "ok")
        self.assertEqual(result["projected"], expected)
        self.assertTrue(self.pub.renew())

    def test_signed_300_and_2000_with_independent_hold_publication_and_replay(self):
        self.assertEqual(self.cases["initial"]["status"], "hypothetical")
        self.assertEqual(self.cases["held"]["status"], "held")
        self.assertEqual(self.cases["held"]["resultDigest"], self.cases["major"]["resultDigest"])
        opening = self.move("initial", "fixture:approved-300")
        self.assertEqual(self.record("initial")["status"], "exact_replay")
        self.assertEqual(self.authorize("initial", "fixture:approved-300")["status"], "exact_replay")
        self.assertEqual(self.pub.apply("fixture:approved-300"),
                         {"status": "exact_replay", "movementDigest": opening, "earned": False})

        self.assertEqual(self.record("held")["status"], "valuation_recorded")
        self.authorize("held", "fixture:held-2000", "incomplete", "unknown")
        self.assertEqual(self.pub.apply("fixture:held-2000"), {"status": "pending_accounting", "earned": False})
        self.projection(1)
        first = self.leaderboard()
        self.assertEqual(first["items"], [{"beneficiary_id": "fixture:a", "amount_minor": 300}])

        self.authorize("major", "fixture:approved-2000")
        self.assertEqual(self.pub.apply("fixture:approved-2000")["status"], "hypothetical_recorded")
        self.assertFalse(self.pub.renew())
        self.assertEqual(self.leaderboard()["generation"], first["generation"])
        self.projection(1)
        second = self.leaderboard(page=1)
        self.assertEqual(self.leaderboard(first["epoch"], first["generation"])["status"], "stale_cursor")
        self.assertEqual(second["items"], [{"beneficiary_id": "fixture:c", "amount_minor": 2000}])
        self.assertEqual(self.leaderboard(second["epoch"], second["generation"], 2000, "fixture:c")["items"],
                         first["items"])
        profile = self.pub.read("beneficiary_profile", ("fixture:c", None, None, None, 1))
        self.assertEqual(profile["totalMinor"], 2000)
        self.assertFalse(profile["earned"])
        self.assertEqual(self.db.psql("-c", "select count(*) from contribution_points_v1.events"), "0")
        self.pub.withdraw()
        self.assertEqual(self.leaderboard()["status"], "unavailable")

    def test_atomic_correction_and_conservation_from_signed_new_evidence(self):
        initial = self.move("initial", "fixture:opening")
        self.projection(1)
        replacement = self.move("correction", "fixture:correction", predecessor=initial)
        self.assertNotEqual(initial, replacement)
        self.projection(1)
        shares = {row["beneficiary_id"]: row["amount_minor"] for row in self.leaderboard()["items"]}
        self.assertEqual(shares, {"fixture:a": 334, "fixture:b": 333, "fixture:c": 333})
        self.assertEqual(self.pub.previous["member_count"], 2)
        self.assertEqual(self.db.psql("-c", f"select previous_movement_digest from {shadow.WRITER}.movements "
                                       f"where digest={Q(replacement)}"), initial)

    def test_role_boundaries_amount_lineage_and_competing_valuations(self):
        self.assertEqual(self.db.psql("-c", "show listen_addresses"), "")
        with self.assertRaises(subprocess.CalledProcessError) as disabled:
            self.db.psql("-c", f"set role {shadow.WRITER}_runner; select {shadow.WRITER}.apply_shadow('fixture:unused')")
        self.assertIn("writer is disabled", disabled.exception.stderr)
        with self.assertRaises(subprocess.CalledProcessError) as direct:
            self.db.psql("-c", f"select * from {shadow.WRITER}.movements", user=shadow.READER)
        self.assertIn("permission denied", direct.exception.stderr)
        with self.assertRaises(subprocess.CalledProcessError) as cross_role:
            self.db.call(f"{shadow.WRITER}_runner", shadow.WRITER, "record_valuation", ("{}", digest("{}"), None))
        self.assertIn("permission denied", cross_role.exception.stderr)
        forged = self.cases["initial"]["payload"].replace('"amountMinor":300', '"amountMinor":2000')
        with self.assertRaises(subprocess.CalledProcessError) as wrong_amount:
            self.pub.record_valuation(forged, digest(forged))
        self.assertIn("amount does not match the registered band", wrong_amount.exception.stderr)
        with self.assertRaises(subprocess.CalledProcessError) as wrong_binding:
            self.authorize("initial", "fixture:missing-result")
        self.assertIn("differs from exact scorer lineage", wrong_binding.exception.stderr)
        self.record("initial")
        self.record("conflict")
        self.authorize("initial", "fixture:competing")
        self.assertEqual(self.pub.apply("fixture:competing")["status"], "competing_valuations")
        self.assertEqual(self.db.psql("-c", f"select count(*) from {shadow.WRITER}.movements"), "0")

    def test_expired_unsettled_authorization_allows_fresh_opening(self):
        self.record("conflict")
        self.authorize("conflict", "fixture:expired-slot", deadline="2001-01-01T00:00:00Z")
        self.assertEqual(self.pub.apply("fixture:expired-slot")["status"], "authorization_stale")
        movement = self.move("initial", "fixture:fresh-opening")
        self.projection(1)
        self.assertEqual(self.leaderboard()["items"], [{"beneficiary_id": "fixture:a", "amount_minor": 300}])
        self.assertEqual(self.db.psql("-c", f"select count(*) from {shadow.WRITER}.authorizations"), "2")
        self.authorize("conflict", "fixture:old-slot-new-authority")
        self.assertEqual(self.pub.apply("fixture:old-slot-new-authority")["status"], "movement_conflict")
        self.assertEqual(self.pub.apply("fixture:fresh-opening")["movementDigest"], movement)

    def test_revoked_unsettled_authorization_allows_fresh_correction(self):
        opening = self.move("initial", "fixture:opening")
        self.projection(1)
        self.record("conflict", opening)
        self.authorize("conflict", "fixture:revoked-slot", predecessor=opening)
        self.record("correction", opening)
        self.authorize("correction", "fixture:fresh-correction", predecessor=opening)
        self.assertEqual(self.pub.apply("fixture:fresh-correction")["status"], "competing_valuations")
        self.db.call("lts_recognition_shadow_custodian", "lts_recognition_shadow_control", "revoke_authorization",
                     ("fixture:revoked-slot", digest("withdrawn accounting evidence")))
        self.assertEqual(self.pub.apply("fixture:fresh-correction")["status"], "hypothetical_recorded")
        self.projection(1)
        shares = {row["beneficiary_id"]: row["amount_minor"] for row in self.leaderboard()["items"]}
        self.assertEqual(shares, {"fixture:a": 334, "fixture:b": 333, "fixture:c": 333})
        self.assertEqual(self.pub.previous["member_count"], 2)
        historical = self.db.psql("-c", f"select payload from {shadow.WRITER}.valuations "
                                  f"where digest={Q(self.cases['conflict']['resultDigest'])}")
        self.assertEqual(historical, self.cases["conflict"]["payload"])
        self.assertEqual(self.pub.apply("fixture:opening")["movementDigest"], opening)

    def test_expired_overlap_or_unresolved_authorization_still_holds(self):
        self.record("conflict")
        self.record("initial")
        self.authorize("initial", "fixture:evaluated")
        for idx, (coverage, overlap) in enumerate((("complete", "equivalent"), ("incomplete", "unknown"))):
            with self.subTest(coverage=coverage, overlap=overlap):
                self.authorize("conflict", f"fixture:older-{idx}", coverage, overlap,
                               deadline="2001-01-01T00:00:00Z")
                self.assertEqual(self.pub.apply("fixture:evaluated")["status"], "competing_valuations")
        self.assertEqual(self.db.psql("-c", f"select count(*) from {shadow.WRITER}.movements"), "0")

    def test_fresh_competing_authorization_is_serialized_with_apply(self):
        self.record("conflict")
        self.authorize("conflict", "fixture:expired-slot", deadline="2001-01-01T00:00:00Z")
        self.record("initial")
        self.authorize("initial", "fixture:serialized-apply")
        challenger = self.cases["conflict"]
        locker = subprocess.Popen([self.db.binary / "psql", "-XqAt", "-h", self.db.path, "-U", shadow.OWNER,
            "-d", shadow.DATABASE, "-v", "ON_ERROR_STOP=1"], env=shadow.TOOLS, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        try:
            locker.stdin.write(f"begin; set local {shadow.WRITER}.mode='shadow'; "
                               f"set local role {shadow.WRITER}_accounting; "
                               f"select {shadow.WRITER}.authorize_shadow('fixture:competing-now',"
                               f"{Q(challenger['resultDigest'])},{Q(challenger['accountingDigest'])},"
                               f"'complete','clear',null,{Q(AUTHORIZE_UNTIL)});\n")
            locker.stdin.flush()
            self.assertEqual(json.loads(locker.stdout.readline())["status"], "authorization_recorded")
            with ThreadPoolExecutor(max_workers=1) as pool:
                applying = pool.submit(self.pub.apply, "fixture:serialized-apply")
                try:
                    deadline = time.monotonic() + 2
                    while time.monotonic() < deadline:
                        if self.db.psql("-c", "select exists(select from pg_stat_activity where wait_event='advisory' "
                                        "and query like '%apply_shadow%fixture:serialized-apply%')") == "t":
                            break
                        time.sleep(.025)
                    else:
                        self.fail("Runner did not wait for the concurrent canonical authorization")
                finally:
                    locker.stdin.write("commit;\n")
                    locker.stdin.flush()
                self.assertEqual(applying.result(timeout=3)["status"], "competing_valuations")
        finally:
            locker.communicate("\\q\n", timeout=3)
        self.assertEqual(self.db.psql("-c", f"select count(*) from {shadow.WRITER}.movements"), "0")

    def race_behind_fixture_transaction(self, opening, contender, query_label):
        holder = subprocess.Popen([self.db.binary / "psql", "-XqAt", "-h", self.db.path, "-U", shadow.OWNER,
            "-d", shadow.DATABASE, "-v", "ON_ERROR_STOP=1"], env=shadow.TOOLS, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        try:
            holder.stdin.write(f"begin; set local statement_timeout='5s'; {opening} select 'fixture-ready';\n")
            holder.stdin.flush()
            lines = []
            for line in holder.stdout:
                if line.strip() == "fixture-ready":
                    break
                lines.append(line)
            else:
                self.fail("Fixture didn't reach the transaction barrier")
            with ThreadPoolExecutor(max_workers=1) as pool:
                applying = pool.submit(contender)
                try:
                    deadline = time.monotonic() + 2
                    while time.monotonic() < deadline:
                        if self.db.psql("-c", "select exists(select from pg_stat_activity where wait_event='advisory' "
                                         f"and position({Q(query_label)} in query)>0)") == "t":
                            break
                        time.sleep(.025)
                    else:
                        self.fail("The competing SQL writer did not wait for the scope lock")
                finally:
                    holder.stdin.write("commit;\n")
                    holder.stdin.flush()
                return lines, applying.result(timeout=3)
        finally:
            holder.communicate("\\q\n", timeout=3)

    def compatibility_pool(self, name, event, purpose=None):
        valuation = self.cases[name]["valuation"]
        work = Q(valuation["workId"])
        basis = Q(purpose or valuation["purposeId"])
        return (f"insert into contribution_points_v1.events(id,work_id,basis,kind,command,acknowledgment) "
                f"values ({Q(event)},{work},{basis},'prepare','{{}}','{{}}'); "
                f"insert into contribution_points_v1.pools values ({work},{basis},{Q(event)},500);")

    def test_scoped_shadow_writers_serialize_compatibility_and_automated_openings_in_both_directions(self):
        # 029 is a compatibility fixture, not the live SQL/KV writer inventory.
        self.record("initial")
        self.authorize("initial", "fixture:working-compatibility-first")
        _, later = self.race_behind_fixture_transaction(
            self.compatibility_pool("initial", "fixture:compatibility-opening"),
            lambda: self.pub.apply("fixture:working-compatibility-first"), "fixture:working-compatibility-first")
        self.assertEqual(later, {"status": "legacy_overlap", "earned": False})

        self.record("major")
        self.authorize("major", "fixture:working-automated-first")
        opening = (f"set local role {shadow.WRITER}_runner; set local {shadow.WRITER}.mode='shadow'; "
                   f"select {shadow.WRITER}.apply_shadow('fixture:working-automated-first');")
        def delayed_compatibility():
            return subprocess.run([self.db.binary / "psql", "-XqAt", "-h", self.db.path, "-U", shadow.OWNER,
                "-d", shadow.DATABASE, "-v", "ON_ERROR_STOP=1", "-c",
                "set statement_timeout='5s'; " + self.compatibility_pool("major", "fixture:delayed-compatibility")],
                env=shadow.TOOLS, capture_output=True, text=True, timeout=7)

        committed, rejected = self.race_behind_fixture_transaction(opening, delayed_compatibility,
                                                                  "fixture:delayed-compatibility")
        self.assertEqual(json.loads(committed[0])["status"], "hypothetical_recorded")
        self.assertNotEqual(rejected.returncode, 0)
        self.assertIn("canonical pool is already reserved", rejected.stderr)
        self.assertEqual(self.db.psql("-c", "select id from contribution_points_v1.events"), "fixture:compatibility-opening")
        self.assertEqual(self.db.psql("-c", f"select authorization_id from {shadow.WRITER}.movements"),
                         "fixture:working-automated-first")
        total = self.db.psql("-c", "select sum(original_amount) from contribution_points_v1.pools")
        self.assertEqual(total, "500")

    def test_scoped_shadow_pair_lock_cannot_prove_that_a_purpose_alias_is_distinct(self):
        # Model the same effect under a second basis label in the two disposable
        # protocols. The old pair lock has no semantic authority over the label.
        self.db.psql("-c", self.compatibility_pool("initial", "fixture:prior-same-effect", "fixture:alternate-purpose"))
        self.move("initial", "fixture:second-same-effect")
        self.assertEqual(self.db.psql("-c", "select count(*) from contribution_points_v1.pools"), "1")
        self.assertEqual(self.db.psql("-c", f"select count(*) from {shadow.WRITER}.movements"), "1")
        self.assertEqual(self.pub.apply("fixture:second-same-effect")["status"], "exact_replay")

    def test_existing_legacy_pool_and_concurrent_exact_replay(self):
        self.db.psql("-c", """
            insert into contribution_points_v1.events(id, work_id, basis, kind, command, acknowledgment)
                values ('fixture:historical', 'fixture:major', 'e02:checking-efficiency', 'prepare', '{}', '{}');
            insert into contribution_points_v1.pools values
                ('fixture:major', 'e02:checking-efficiency', 'fixture:historical', 500);
        """)
        self.record("major")
        self.authorize("major", "fixture:legacy-overlap")
        self.assertEqual(self.pub.apply("fixture:legacy-overlap")["status"], "legacy_overlap")
        self.record("initial")
        self.authorize("initial", "fixture:parallel")
        with ThreadPoolExecutor(max_workers=2) as pool:
            outcomes = list(pool.map(self.pub.apply, ["fixture:parallel"] * 2))
        self.assertEqual({row["status"] for row in outcomes}, {"hypothetical_recorded", "exact_replay"})
        self.assertEqual(len({row["movementDigest"] for row in outcomes}), 1)
        self.projection(1)
        self.assertEqual(self.leaderboard()["items"], [{"beneficiary_id": "fixture:a", "amount_minor": 300}])

    def test_expiry_after_custodian_lock_aborts_source_and_outbox(self):
        self.record("initial")
        locker = subprocess.Popen([self.db.binary / "psql", "-XqAt", "-h", self.db.path, "-U", shadow.OWNER,
            "-d", shadow.DATABASE, "-v", "ON_ERROR_STOP=1"], env=shadow.TOOLS, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        try:
            locker.stdin.write("begin; update lts_recognition_shadow_control.scope set paused=false; select 'locked';\n")
            locker.stdin.flush()
            self.assertEqual(locker.stdout.readline().strip(), "locked")
            expires = self.db.psql("-c", "select clock_timestamp() + interval '2 seconds'")
            self.authorize("initial", "fixture:expiry-wait", deadline=expires)
            with ThreadPoolExecutor(max_workers=1) as pool:
                applying = pool.submit(self.pub.apply, "fixture:expiry-wait")
                try:
                    deadline = time.monotonic() + 1.5
                    while time.monotonic() < deadline:
                        if self.db.psql("-c", "select exists(select from pg_stat_activity where wait_event_type='Lock' "
                                        "and query like '%apply_shadow%fixture:expiry-wait%')") == "t":
                            break
                        time.sleep(.025)
                    else:
                        self.fail("Runner never reached the custody lock before expiry")
                    self.db.psql("-c", f"select pg_sleep(greatest(0, extract(epoch from ({Q(expires)}::timestamptz "
                                        "- clock_timestamp()))) + 0.05)")
                finally:
                    locker.stdin.write("commit;\n")
                    locker.stdin.flush()
                with self.assertRaises(subprocess.CalledProcessError) as expired:
                    applying.result(timeout=3)
                self.assertIn("authorization expired before movement", expired.exception.stderr)
        finally:
            locker.communicate("\\q\n", timeout=3)
        self.assertEqual(self.db.psql("-c", f"select count(*) from {shadow.WRITER}.movements"), "0")
        self.assertEqual(self.db.psql("-c", "select count(*) from lts_recognition_projection.outbox"), "0")

    def test_census_withdraws_previously_complete_cut_after_missing_outbox(self):
        self.move("initial", "fixture:complete-cut")
        self.projection(1)
        self.assertEqual(self.leaderboard()["status"], "available")
        self.db.psql("-c", f"alter table {shadow.WRITER}.movements disable trigger lts_recognition_projection_event")
        self.move("major", "fixture:missing-membership")
        self.db.psql("-c", f"alter table {shadow.WRITER}.movements enable trigger lts_recognition_projection_event")
        self.assertFalse(self.pub.renew())
        self.assertTrue(self.pub.withdrawn)
        self.assertEqual(self.leaderboard()["status"], "unavailable")
        self.assertGreater(int(self.pub.floor.read_text()), self.pub.epoch)


if __name__ == "__main__":
    unittest.main()
