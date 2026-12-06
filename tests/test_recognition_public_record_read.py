"""A dependency-only PostgreSQL test for the native public record cut."""

from hashlib import sha256
import os
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
import sys
sys.path[:0] = [str(ROOT / "scripts" / p) for p in ("recognition-accounting", "recognition-publication")]
from records import RecordReader, encode
from shadow_publication import READER, ShadowDatabase, ShadowPublication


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


if __name__ == "__main__":
    unittest.main()
