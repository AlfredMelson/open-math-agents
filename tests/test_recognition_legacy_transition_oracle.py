"""Independent synthetic retirement model. SQLite exercises one shared fence only.

    python3 tests/test_recognition_legacy_transition_oracle.py
"""

from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from dataclasses import dataclass, replace
from json import dumps
from pathlib import Path
import sqlite3
from tempfile import TemporaryDirectory
from threading import Barrier, Event
import unittest


@dataclass(frozen=True)
class Claim:
    effect: str
    source_ref: str
    target: str = "math:root"
    actor: str = "github:10"
    observed_at: int = 0  # Receipt/verification/worker chronology cannot select the regime.


# The source identities represent exact retained membership under the cut. The
# fixture takes signatures, policy and the semantic alias relation as prevalidated.
OPENING = {"earned": ("sql:old-accepted", "legacy-v1", (("github:10", 1800), ("github:20", 900)))}
PROTECTED = {
    "proof": ("ordinary:pr:head:blob", "legacy-v2", (("github:10", 1200),)),
    "batch": ("batch:pr:head:path", "legacy-v2", (("github:10", 600),)),
    "receipt": ("d1:sequence:hash", "legacy-v2", (("github:10", 800),)),
    "step": ("old-reduction:version:H1", "legacy-v2", (("github:10", 500),)),
    "closure": ("old-reduction:version:closed", "legacy-v2", (("github:10", 100),)),
}
POST_CUT = {"independent": ("new-generation:exact-receipt", "contribution-v1", (("github:10", 300),))}


def regime(claim, complete_routes=True):
    for table, kind in [(OPENING, "legacy-earned"), (PROTECTED, "legacy-protected"), (POST_CUT, "prospective")]:
        entry = table.get(claim.effect)
        if entry:
            source, policy, amounts = entry
            if claim.source_ref != source or claim.actor not in dict(amounts):
                return "held", None, ()
            if kind == "prospective" and not complete_routes:
                return "held", None, ()
            return kind, policy, amounts
    return "held", None, ()


def open_store(path):
    return sqlite3.connect(path, isolation_level="IMMEDIATE", timeout=3.0)


def initialise(path):
    with closing(open_store(path)) as db, db:
        db.executescript("""
          CREATE TABLE fence (epoch INTEGER NOT NULL);
          INSERT INTO fence VALUES (1);
          CREATE TABLE pool (effect TEXT PRIMARY KEY, policy TEXT NOT NULL, amounts TEXT NOT NULL, opening INTEGER NOT NULL);
          CREATE TABLE outbox (effect TEXT PRIMARY KEY, event TEXT NOT NULL);
        """)
        for effect, (_, policy, amounts) in OPENING.items():
            db.execute("INSERT INTO pool VALUES (?, ?, ?, 1)", (effect, policy, dumps(amounts)))


def advance(path, *, before_lock=lambda: None, inside_lock=lambda: None):
    with closing(open_store(path)) as db, db:
        before_lock()
        db.execute("BEGIN IMMEDIATE")
        inside_lock()
        db.execute("UPDATE fence SET epoch = 2 WHERE epoch = 1")


def release(path, claim, writer, epoch, *, ready=True, before_lock=lambda: None, inside_lock=lambda: None):
    with closing(open_store(path)) as db, db:
        before_lock()
        db.execute("BEGIN IMMEDIATE")
        inside_lock()
        current_epoch, = db.execute("SELECT epoch FROM fence").fetchone()
        if epoch != current_epoch:
            return "stale-fence"
        if writer not in ({"legacy"} if epoch == 1 else {"drainer", "new"}):
            return "writer-fenced"
        kind, policy, amounts = regime(claim)
        if kind == "held":
            return "held"
        if (writer == "new") != (kind == "prospective"):
            return "wrong-regime"
        prior = db.execute("SELECT policy, amounts, opening FROM pool WHERE effect = ?", (claim.effect,)).fetchone()
        if prior:
            if prior[:2] != (policy, dumps(amounts)):
                return "held"
            return "opening-replay" if prior[2] else "replay"
        if not ready:
            return "held"
        db.execute("INSERT INTO pool VALUES (?, ?, ?, 0)", (claim.effect, policy, dumps(amounts)))
        db.execute("INSERT INTO outbox VALUES (?, ?)", (claim.effect, "released"))
        return "released"


class LegacyTransitionTests(unittest.TestCase):
    def test_exact_frontier_survives_verification_merge_credit_and_recovery_delay(self):
        for effect, (source, policy, amounts) in PROTECTED.items():
            for delivery in [-1, 0, 100000]:
                with self.subTest(effect=effect, delivery=delivery):
                    self.assertEqual(regime(Claim(effect, source, observed_at=delivery)), ("legacy-protected", policy, amounts))
        self.assertEqual(regime(Claim("independent", POST_CUT["independent"][0]))[0], "prospective")

    def test_lease_quotes_gaps_identity_changes_and_head_aliases_do_not_select_regime(self):
        unresolved = [Claim("proof", "lease:quote-only"), Claim("proof", "ordinary:pr:edited-head"),
                      Claim("proof", PROTECTED["proof"][0], actor="github:99"),
                      Claim("receipt", "d1:same-sequence:different-hash"), Claim("unknown", "lost-retry:old-date")]
        for claim in unresolved:
            self.assertEqual(regime(claim)[0], "held")
        self.assertEqual(regime(Claim("independent", POST_CUT["independent"][0]), complete_routes=False)[0], "held")

    def test_old_held_branches_and_opening_shares_survive_without_new_earnings(self):
        with TemporaryDirectory() as work:
            path = Path(work) / "transition.sqlite"
            initialise(path)
            advance(path)
            earned = Claim("earned", OPENING["earned"][0])
            step = Claim("step", PROTECTED["step"][0])
            closure = Claim("closure", PROTECTED["closure"][0])
            self.assertEqual(release(path, earned, "drainer", 2), "opening-replay")
            for claim in [step, closure]:
                self.assertEqual(release(path, claim, "drainer", 2, ready=False), "held")
                self.assertEqual(release(path, claim, "new", 2), "wrong-regime")
                self.assertEqual(release(path, claim, "drainer", 2), "released")
            independent = Claim("independent", POST_CUT["independent"][0], target=step.target)
            self.assertEqual(release(path, independent, "new", 2), "released")
            with closing(open_store(path)) as db:
                self.assertEqual(db.execute("SELECT amounts FROM pool WHERE effect='earned'").fetchone()[0], dumps(OPENING["earned"][2]))
                self.assertEqual(db.execute("SELECT effect FROM outbox ORDER BY effect").fetchall(), [("closure",), ("independent",), ("step",)])

    def test_old_writer_races_epoch_change_and_recovers_exactly_once(self):
        claim = Claim("receipt", PROTECTED["receipt"][0])
        for first in ["legacy", "epoch"]:
            with self.subTest(first=first), TemporaryDirectory() as work:
                path = Path(work) / "race.sqlite"
                initialise(path)
                locked = Event()
                contend = Barrier(2, timeout=3)

                def inside_first_lock():
                    locked.set()
                    contend.wait()

                def competing_write():
                    self.assertTrue(locked.wait(3))
                    contend.wait()

                with ThreadPoolExecutor(max_workers=2) as threads:
                    if first == "legacy":
                        old = threads.submit(release, path, claim, "legacy", 1, inside_lock=inside_first_lock)
                        new_epoch = threads.submit(advance, path, before_lock=competing_write)
                    else:
                        new_epoch = threads.submit(advance, path, inside_lock=inside_first_lock)
                        old = threads.submit(release, path, claim, "legacy", 1, before_lock=competing_write)
                    self.assertEqual(old.result(timeout=5), "released" if first == "legacy" else "stale-fence")
                    new_epoch.result(timeout=5)
                self.assertEqual(release(path, claim, "new", 2), "wrong-regime")
                self.assertEqual(release(path, claim, "legacy", 2), "writer-fenced")
                self.assertEqual(release(path, claim, "maintenance", 2), "writer-fenced")
                recovered = release(path, replace(claim, observed_at=999), "drainer", 2)
                self.assertEqual(recovered, "replay" if first == "legacy" else "released")
                self.assertEqual(release(path, claim, "drainer", 2), "replay")
                with closing(open_store(path)) as db:
                    self.assertEqual(db.execute("SELECT effect FROM outbox").fetchall(), [("receipt",)])


if __name__ == "__main__":
    unittest.main()
