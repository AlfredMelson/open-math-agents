"""A dependency-only PostgreSQL test for the native public record cut."""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from urllib.parse import quote as url_quote

ROOT = Path(__file__).resolve().parents[1]
import sys
sys.path[:0] = [str(ROOT / "scripts" / p) for p in ("recognition-accounting", "recognition-publication", "recognition-integration")]
from records import RecordReader, encode
from review_service import review_publication
from shadow_publication import READER, ShadowDatabase, ShadowPublication, quote


class PublishedRecords(unittest.TestCase):
    def test_scoped_keyset_renewal_and_withdrawal(self):
        postgres = Path(os.environ["CPV1_PG_BINDIR"])
        actor = "github:18446744073709551615"
        records = [
            {"id": f"fixture:work-{i}", "targetId": "fixture-interval-cover.R1.H1",
             "title": f"Pending interval observation {i}", "summary": "Scope awaits independent verification.",
             "category": {"id": "E01", "title": "Meaningfully shorter proof"},
             "capturedAt": "2026-03-08T12:00:00Z", "status": "pending", "provenance": "synthetic",
             "contributors": [{"id": actor, "handle": "fixture-prover", "role": "Submitting account"}],
             "evidence": [], "valuation": None, "accounting": "unresolved", "earned": False}
            for i in range(2)
        ]
        manifest = sha256(encode(records).encode()).hexdigest()
        with tempfile.TemporaryDirectory(prefix="lts-record-read-", dir="/tmp") as directory:
            with ShadowDatabase(postgres, Path(directory)).running() as database:
                publication = ShadowPublication(database, manifest, [actor])
                with self.assertRaisesRegex(ValueError, "do not match"):
                    RecordReader(publication, [], READER, "d" * 64)
                reader = RecordReader(publication, records, READER, "d" * 64)
                endpoint = "/recognition/v1/records"
                self.assertEqual(reader.read(endpoint)[0], 503)
                self.assertTrue(publication.renew())
                code, first = reader.read(endpoint + "?limit=1&q=interval")
                self.assertEqual(code, 200)
                self.assertFalse(first["records"][0]["earned"])
                second_url = endpoint + "?limit=1&q=interval&cursor=" + first["nextCursor"]
                self.assertEqual(reader.read(second_url)[1]["records"][0]["id"], "fixture:work-1")
                with self.assertRaisesRegex(ValueError, "cursor"):
                    reader.read(second_url.replace("q=interval", "q=other"))
                self.assertEqual(len(reader.read(endpoint + "?view=contributor&id=fixture-prover")[1]["records"]), 2)
                self.assertEqual(len(reader.read(endpoint + "?view=target&id=fixture-interval-cover.R1.H1")[1]["records"]), 2)
                self.assertEqual(reader.read(endpoint + "?view=work&id=fixture:absent")[0], 404)
                self.assertTrue(publication.renew())
                self.assertEqual(reader.read(second_url)[0], 409)
                publication.withdraw()
                self.assertEqual(reader.read(endpoint)[0], 503)


class MathematicalPublishedRecords(unittest.TestCase):
    def setUp(self):
        node = shutil.which("node")
        if not node:
            self.skipTest("Node is required for the actual valuation fixture")
        path = self.enterContext(tempfile.TemporaryDirectory(prefix="lts-math-record-read-", dir="/tmp"))
        # The default native fixture is the version intended for the actual review launcher.
        self.reader, self.publication, self.records, self.moves = self.enterContext(
            review_publication(Path(path), Path(os.environ["CPV1_PG_BINDIR"]), node)
        )
        self.endpoint = "/recognition/v1/records"

    def test_native_mixed_cut_reads_all_five_mathematical_routes_and_preserves_legacy_cases(self):
        code, result = self.reader.read(self.endpoint)
        self.assertEqual(code, 200)
        self.assertEqual(result["schema"], "lts.recognition.public.v2")
        actual_policies = {(policy["revision"], policy["digest"]) for policy in result["mathematicalPolicies"]}
        self.assertEqual(actual_policies, {(contract["revision"], digest)
                                           for digest, (contract, _) in self.publication.mathematical_policies.items()})
        math = [record for record in result["records"] if record["id"].startswith("mathematical:")]
        legacy = [record for record in result["records"] if not record["id"].startswith("mathematical:")]
        self.assertEqual(len(result["records"]), 8)
        self.assertEqual(self.moves, 6)
        self.assertEqual({row["status"] for row in legacy}, {"recognized", "held", "pending"})
        self.assertEqual({(row["category"]["title"], row["valuation"]["amountMinor"], row["valuation"]["band"])
                          for row in math},
                         {("Complete proof", 2000, "major"), ("Complete disproof", 2730, "exceptional"),
                          ("Partial result", 300, "substantive"), ("Reusable lemma", 300, "substantive"),
                          ("Research transfer", 300, "substantive")})
        self.assertEqual(sum(row["valuation"]["amountMinor"] for row in math), 5630)
        self.assertTrue(all(row["earned"] is False for row in result["records"]))
        for row in math:
            work = "?view=work&id=" + url_quote(row["id"])
            self.assertEqual(self.reader.read(self.endpoint + work)[1]["records"], [row])
        contributors = self.reader.read(self.endpoint + "?view=contributor&id=fixture-prover")[1]["records"]
        self.assertEqual(len(contributors), 7)
        target = self.reader.read(self.endpoint + "?view=target&id=fixture-interval-cover.R1.H1")[1]["records"]
        self.assertEqual({row["category"]["title"] for row in target if row["id"].startswith("mathematical:")},
                         {"Reusable lemma"})
        _, first = self.reader.read(self.endpoint + "?limit=1")
        self.assertIsNotNone(first["nextCursor"])
        follow = self.endpoint + "?limit=1&cursor=" + first["nextCursor"]
        self.assertEqual(self.reader.read(follow)[0], 200)
        self.assertTrue(self.publication.renew())
        self.assertEqual(self.reader.read(follow)[0], 409)
        self.assertEqual(self.reader.read(self.endpoint)[0], 200)
        self.publication.withdraw()
        self.assertEqual(self.reader.read(self.endpoint)[0], 503)

    def test_reader_withholds_mismatched_movement_payload_polarity_and_comparison(self):
        record = next(row for row in self.records if row["category"]["title"] == "Complete disproof")
        work_id = quote(record["id"])
        scope = quote(self.publication.scope)
        check = (f"select lts_recognition_records.read_page({scope},{self.publication.epoch},'work',"
                 f"{work_id},1,null,null,null,null,null)")
        def corrupt(statement):
            # Roll back a local owner-simulated storage inconsistency after the real reader checks it.
            row = self.publication.db.psql("-c", "begin; set local lts_automated_points.mode='shadow'; "
                + statement + f"; set local role {READER}; " + check + "; rollback")
            self.assertEqual(json.loads(row)["status"], "unavailable")
        other = next(row for row in self.records if row["category"]["title"] == "Complete proof")
        for path, replacement in (
            ("{valuation,amountMinor}", 9999), ("{category,title}", "Complete proof"),
            ("{earned}", True), ("{targetId}", "fixture:other"),
            ("{valuation,resultDigest}", other["valuation"]["resultDigest"]),
            ("{valuation,policyDigest}", other["valuation"]["policyDigest"]),
            ("{valuation,allocations,0,amountMinor}", 2000),
        ):
            with self.subTest(path=path):
                corrupt(f"update lts_recognition_records.records set record=jsonb_set(record,{quote(path)},"
                        f"{quote(encode(replacement))}) where scope={scope} and id={work_id}")
        corrupt("update lts_recognition_records.mathematical_comparisons set comparison_wire="
                f"replace(comparison_wire,'refutes-exact-claim','proves-exact-claim') where scope={scope} and work={work_id}")
        corrupt(f"delete from lts_recognition_records.mathematical_comparisons where scope={scope} and work={work_id}")
        self.assertEqual(self.reader.read(self.endpoint)[0], 200)


if __name__ == "__main__":
    unittest.main()
