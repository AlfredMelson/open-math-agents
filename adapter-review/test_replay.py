"""Portable replay checks for the exact adapter using synthetic evidence."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
import json
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import unittest

from build_fixtures import FIXTURES, PROGRAMME_COUNTS, REVIEWED, build, fixture_events, native_records
import shadow
from adapter import decisions
from snapshots.native import parse_biology_verdict, parse_mathematics_verdict, parse_physics_result


MANIFEST = FIXTURES / "packets" / "MANIFEST.json"
TOTAL = sum(PROGRAMME_COUNTS.values())


def scratch_guard(scratch):
    scratch = scratch.resolve()
    def check(event, args):
        if event.startswith("socket.") or event in {"subprocess.Popen", "os.system", "os.posix_spawn"}:
            raise RuntimeError(f"operational call in offline reader: {event}")
        if event == "open" and isinstance(args[0], (str, bytes)) and args[2] & (os.O_WRONLY | os.O_RDWR | os.O_CREAT):
            if not Path(os.fsdecode(args[0])).resolve().is_relative_to(scratch):
                raise RuntimeError("attempted write outside the scratch directory")
        if event == "sqlite3.connect" and "mode=ro" not in str(args[0]):
            if not Path(args[0]).resolve().is_relative_to(scratch):
                raise RuntimeError("write-capable SQLite connection outside scratch")
    sys.addaudithook(check)


def readonly(database):
    return sqlite3.connect(database.resolve().as_uri() + "?mode=ro", uri=True)


def state(database):
    with closing(readonly(database)) as db:
        return (
            db.execute("SELECT kind, id, programme, filing, body, trusted FROM event ORDER BY kind, id").fetchall(),
            db.execute("SELECT * FROM snapshot_commit ORDER BY digest").fetchall(),
            db.execute("SELECT digest FROM artifact ORDER BY digest").fetchall(),
        )


class ReplayTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="v2-synthetic-review-")
        self.addCleanup(directory.cleanup)
        self.scratch = Path(directory.name)
        self.database = self.scratch / "shadow.sqlite"

    def command(self, mode, *args):
        return [sys.executable, "-B", __file__, mode, str(self.scratch), *map(str, args)]

    def cli(self, action, manifest=MANIFEST, database=None, digest=REVIEWED, programme=None, code=0):
        args = self.command("cli", action, manifest, database or self.database, "--reviewed-manifest-sha256", digest)
        if programme:
            args.extend(["--programme", programme])
        run = subprocess.run(args, capture_output=True, text=True, timeout=30)
        if code is None:
            self.assertNotEqual(run.returncode, 0)
        else:
            self.assertEqual(run.returncode, code, run.stdout + run.stderr)
        return json.loads(run.stdout) if run.stdout else None

    def test_build_and_reviewed_replay(self):
        rebuilt = self.scratch / "rebuilt"
        self.assertEqual(build(rebuilt), REVIEWED)
        self.assertEqual({path.name for path in rebuilt.iterdir()}, {path.name for path in MANIFEST.parent.iterdir()})
        for path in rebuilt.iterdir():
            self.assertEqual(path.read_bytes(), (MANIFEST.parent / path.name).read_bytes())
        self.assertEqual(self.cli("apply", rebuilt / MANIFEST.name)["inserted"], TOTAL)
        original = self.database.read_bytes()
        self.assertTrue(self.cli("reconcile")["complete"])
        self.assertEqual(self.cli("apply")["inserted"], 0)
        self.assertEqual(self.database.read_bytes(), original)
        events, checkpoints, artifacts = state(self.database)
        expected = sorted(
            (row["kind"], row["id"], row["programme"], row["payload"].get("filing"), shadow.canonical(row), 1)
            for row in fixture_events()
        )
        self.assertEqual(events, expected)
        self.assertEqual({programme: count for _, programme, count in checkpoints}, PROGRAMME_COUNTS)
        self.assertEqual(len(artifacts), 2)
        with closing(readonly(self.database)) as db:
            maths = decisions(db, "fixture:math:filing")
            physics = decisions(db, "fixture:physics:filing")
            biology = decisions(db, "fixture:bio:filing")
        self.assertEqual(maths["decisions"]["acceptance"], "scoped-result-observed")
        self.assertEqual(maths["attempts"][0]["executionContext"], "unresolved")
        self.assertEqual(physics["attempts"], [])
        self.assertEqual(physics["decisions"]["acceptance"], "unresolved")
        self.assertEqual(biology["attempts"][0]["outcome"], "reproducible")
        self.assertEqual(biology["decisions"]["acceptance"], "unresolved")
        self.assertEqual(biology["decisions"]["attribution"], "disputed")
        for record in (maths, physics, biology):
            self.assertEqual(record["decisions"]["valuation"], "unresolved")
            self.assertEqual(record["decisions"]["accounting"], "unresolved")

    def test_native_boundaries(self):
        records = native_records()
        maths = records["mathematics"]["verdict"]
        proof = parse_mathematics_verdict(maths, b"1\n")
        self.assertEqual(proof["ceiling"], "checker-reported-kernel-acceptance")
        self.assertIsNone(proof["checkedArtifact"])
        self.assertIsNone(proof["checkedRevision"])
        statement = maths | {"type": "statement", "file": "statements/example.lean"}
        self.assertEqual(
            parse_mathematics_verdict(statement, b"1\n")["ceiling"], "checker-reported-statement-compile",
        )
        with self.assertRaises(ValueError):
            parse_mathematics_verdict(maths | {"ok": False}, b"1\n")
        with self.assertRaises(ValueError):
            parse_mathematics_verdict(maths, b"1other")
        physics = parse_physics_result(records["physics"])
        self.assertEqual(physics["ceiling"], "maintainer-recorded-result")
        self.assertIsNone(physics["checkedRevision"])
        self.assertIsNone(physics["checkedArtifact"])
        with self.assertRaises(ValueError):
            parse_physics_result(records["physics"] | {"outcome": "proved"})
        with self.assertRaises(ValueError):
            parse_physics_result(records["physics"] | {"verify": "reproducible", "outcome": "reproduced"})
        biology = parse_biology_verdict(records["biology"], "b" * 40)
        self.assertEqual(biology["ceiling"], "workflow-reported-reproducibility")
        self.assertIsNone(biology["checkedArtifact"])
        self.assertIsNone(biology["checkedRevision"])
        self.assertNotIn("reason", biology)
        self.assertNotIn("author", biology)
        with self.assertRaises(ValueError):
            parse_biology_verdict(records["biology"], "c" * 40)
        self.assertEqual(
            parse_biology_verdict(records["biology"] | {"verdict": "needs_review"}, "b" * 40)["ceiling"],
            "workflow-reported-review-needed",
        )

    def test_schema_evolution(self):
        packet = json.loads((MANIFEST.parent / "physics.json").read_bytes())
        original = shadow.decode(shadow.canonical(packet), "Physics")
        legacy = {"snapshotVersion": 1, "programme": "Physics", "events": packet["events"]}
        self.assertEqual(shadow.decode(shadow.canonical(legacy), "Physics"), original)
        bad_packets = [
            packet | {"producerRevision": "unrecognized"},
            packet | {"snapshotVersion": 3},
            packet | {"snapshotVersion": 2.0},
            legacy | {"snapshotVersion": True},
            packet | {"events": [packet["events"][0] | {"version": True}]},
            packet | {"unrecognized": True},
            packet | {"programme": "Mathematics"},
        ]
        for invalid in bad_packets:
            with self.subTest(packet=invalid), self.assertRaises(ValueError):
                shadow.decode(shadow.canonical(invalid), "Physics")

    def test_wrong_manifest_and_foreign_db(self):
        self.cli("apply", digest="0" * 64, code=None)
        self.assertFalse(self.database.exists())
        with closing(sqlite3.connect(self.database)) as db, db:
            db.execute("CREATE TABLE decisions (decision TEXT)")
            db.execute("INSERT INTO decisions VALUES ('pending')")
        original = self.database.read_bytes()
        self.cli("apply", code=None)
        self.assertEqual(self.database.read_bytes(), original)

    def test_concurrent_retries_and_reverse_replay(self):
        expected_packets = list(shadow.packets(MANIFEST, REVIEWED))
        reverse = self.scratch / "reverse.sqlite"
        with closing(shadow.open_shadow(reverse)) as db:
            for snap, programme, rows in reversed(expected_packets):
                shadow.apply(db, snap, programme, dict(reversed(list(rows.items()))))
        with ThreadPoolExecutor(max_workers=3) as executor:
            inserts = list(executor.map(lambda _: self.cli("apply")["inserted"], range(3)))
        self.assertEqual(sum(inserts), TOTAL)
        self.assertEqual(state(reverse), state(self.database))
        self.assertTrue(self.cli("reconcile")["complete"])

    def test_interrupted_transaction_and_checkpoint(self):
        expected_first = PROGRAMME_COUNTS["Mathematics"]
        for mode, surviving in [("transaction", 0), ("checkpoint", expected_first)]:
            with self.subTest(mode=mode):
                database = self.scratch / f"interrupted-{mode}.sqlite"
                run = subprocess.run(
                    self.command("interrupt", MANIFEST, REVIEWED, database, mode),
                    capture_output=True, text=True, timeout=30,
                )
                self.assertEqual(run.returncode, 77, run.stdout + run.stderr)
                events, checkpoints, artifacts = state(database)
                self.assertEqual(len(events), surviving)
                self.assertEqual(checkpoints, [])
                self.assertEqual(len(artifacts), int(bool(surviving)))
                self.assertFalse(self.cli("reconcile", database=database, code=2)["complete"])
                self.assertEqual(self.cli("apply", database=database)["inserted"], TOTAL - surviving)
                self.assertTrue(self.cli("reconcile", database=database)["complete"])

    def test_corrupt_packet_and_isolated_healthy_lanes(self):
        broken = self.scratch / "broken"
        shutil.copytree(MANIFEST.parent, broken)
        physics = broken / "physics.json"
        physics.write_bytes(b"partial")
        manifest = broken / MANIFEST.name
        self.cli("apply", manifest, code=None)
        self.assertFalse(self.database.exists())
        self.cli("apply", manifest, programme="Physics", code=None)
        for programme in ("Mathematics", "Biology"):
            self.assertEqual(self.cli("apply", manifest, programme=programme)["inserted"], PROGRAMME_COUNTS[programme])
        shutil.copyfile(MANIFEST.parent / physics.name, physics)
        self.assertEqual(self.cli("apply", manifest, programme="Physics")["inserted"], PROGRAMME_COUNTS["Physics"])
        self.assertTrue(self.cli("reconcile", manifest)["complete"])

    def test_detected_drift_and_local_rebuild(self):
        self.cli("apply")
        original = state(self.database)
        faults = {
            "event": "UPDATE event SET body=x'7b7d' WHERE kind='filing'",
            "review": "UPDATE event SET trusted=0 WHERE kind='filing'",
            "programme": "UPDATE event SET programme='Physics' WHERE programme='Biology'",
            "filing": "UPDATE event SET filing=NULL WHERE filing IS NOT NULL",
            "identity": "PRAGMA application_id=0",
            "artifact": "DELETE FROM artifact",
            "extra-checkpoint": "INSERT INTO snapshot_commit VALUES('fixture-extra','Biology',0)",
            "absent-checkpoint": "DELETE FROM snapshot_commit WHERE programme='Physics'",
        }
        for field, query in faults.items():
            with self.subTest(field=field):
                altered = self.scratch / f"{field}.sqlite"
                shutil.copyfile(self.database, altered)
                with closing(sqlite3.connect(altered)) as db, db:
                    db.execute(query)
                self.assertFalse(self.cli("reconcile", database=altered, code=2)["complete"])
        self.database.unlink()
        self.assertEqual(self.cli("apply")["inserted"], TOTAL)
        self.assertEqual(state(self.database), original)


def child():
    mode, scratch, *args = sys.argv[1:]
    scratch_guard(Path(scratch))
    if mode == "cli":
        sys.argv = [str(shadow.HERE / "shadow.py"), *args]
        return shadow.main()
    manifest, reviewed, database, fault = args
    first = next(shadow.packets(Path(manifest), reviewed))
    inserts = 0

    def stop_after_write(sql):
        nonlocal inserts
        statement = sql.strip().upper()
        if statement.startswith("INSERT INTO EVENT "):
            inserts += 1
            if fault == "transaction" and inserts == 2:
                os._exit(77)
        if fault == "checkpoint" and statement.startswith("INSERT OR IGNORE INTO SNAPSHOT_COMMIT "):
            os._exit(77)

    with closing(shadow.open_shadow(Path(database))) as db:
        db.set_trace_callback(stop_after_write)
        shadow.apply(db, *first)
    return 3


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] in {"cli", "interrupt"}:
        sys.exit(child())
    unittest.main()
