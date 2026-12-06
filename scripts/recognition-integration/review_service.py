"""Run an isolated evidence-to-native-publication review against the actual components."""

import argparse
from collections import Counter
from contextlib import contextmanager
from datetime import datetime, timedelta, timezone
import hashlib
from http.server import ThreadingHTTPServer
import json
import os
from pathlib import Path
import secrets
import signal
import subprocess
import sys
import threading
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "scripts" / p) for p in ("recognition-accounting", "recognition-publication")]
from records import RecordReader, encode, handler
from shadow_publication import READER, ShadowDatabase, ShadowPublication


def evaluated_fixture(node, script, database, *options):
    # The processor runs with no upstream credentials and no runtime source requests.
    output = subprocess.run([node, ROOT / script, database, *options],
                            capture_output=True, text=True, timeout=15, cwd=ROOT,
                            env={"PATH": os.defpath})
    if output.returncode:
        raise RuntimeError(f"Local fixture evaluation failed: {output.stderr.strip()}")
    return json.loads(output.stdout)


@contextmanager
def review_publication(scratch, postgres, node, *, mathematical_fixture="--native"):
    benchmark = evaluated_fixture(node, "scripts/recognition-integration/evidence.mjs", scratch / "evidence.sqlite")
    mathematics = evaluated_fixture(node, "tests/fixtures/recognition-mathematical-lifecycle.mjs",
                                    scratch / "math.sqlite", mathematical_fixture)
    records = benchmark["records"] + mathematics["records"]
    actors = sorted(set(benchmark["actorIds"] + mathematics["actorIds"]))
    manifest = hashlib.sha256(encode(records).encode()).hexdigest()
    with ShadowDatabase(postgres, scratch, strict_semantic=True).running() as database:
        publication = ShadowPublication(database, manifest, actors, semantic_frontier_digest=benchmark["frontierDigest"],
                                        semantic_frontier_wire=benchmark["frontierWire"],
                                        mathematical_policies=mathematics["policies"])
        allocations = Counter()
        expires = (datetime.now(timezone.utc) + timedelta(minutes=5)).isoformat()

        def record(write):
            recorded = publication.record_valuation(write["payload"], write["digest"])
            if recorded["status"] != "valuation_recorded":
                raise RuntimeError("The journal refused the actual scoring wire")

        def move(write, accounting_digest):
            event = "fixture:integrated-" + write["digest"]
            grant = publication.authorize(event, write["digest"], "complete", "clear", expires,
                                          evidence_digest=accounting_digest)
            result = publication.apply(event)
            if grant["status"] != "authorization_recorded" or result["status"] != "hypothetical_recorded":
                raise RuntimeError("Expected the independently bound hypothetical movement")
            for share in json.loads(write["payload"])["allocations"]:
                allocations[share["beneficiaryId"]] += share["minor"]

        expected_movements = 0
        for write in benchmark["writes"]:
            record(write)
            binding = write["semanticBinding"]
            if binding is None:
                continue
            bound = publication.bind_effect(write["digest"], binding["sourceBody"],
                                            source_digest=binding["sourceDigest"],
                                            identity_digest=binding["identityDigest"],
                                            accounting_issuer=binding["accountingIssuer"],
                                            accounting_digest=binding["accountingDigest"],
                                            scope_digest=binding["scopeDigest"],
                                            frontier_digest=binding["frontierDigest"])
            if (bound["status"] != "semantic_binding_recorded" or bound["valuationDigest"] != write["digest"]
                    or bound["workId"] != binding["sourceBody"]["workId"]):
                raise RuntimeError("The journal refused the exact semantic effect binding")
            move(write, binding["accountingDigest"])
            expected_movements += 1

        witnesses = {}
        cut = mathematics["cutDigest"]
        if "achievementsWire" in mathematics:
            publication.activate_general_mathematical_cut(mathematics["cutWire"], cut,
                                                          mathematics["achievementsWire"], mathematics["achievementsDigest"])
        else:
            publication.activate_mathematical_cut(mathematics["cutWire"], cut)
        for write in mathematics["writes"]:
            record(write)
            binding = write["binding"]
            bound = publication.bind_mathematical_effect(write["digest"], binding["decisionDigest"],
                                                         binding["accountingDigest"], binding["accountingIssuer"], cut)
            if bound["status"] != "mathematical_binding_recorded":
                raise RuntimeError("The journal refused the exact mathematical effect binding")
            move(write, binding["accountingDigest"])
            expected_movements += 1
            witnesses[write["workId"]] = write["comparisonWire"]

        projection = publication.project()
        if projection["status"] != "ok" or projection["projected"] != expected_movements:
            raise RuntimeError("The transactional outbox did not produce the expected movement count")
        if not publication.renew():
            raise RuntimeError("The independent reconciler refused the initial cut")
        totals = publication.read("leaderboard", (None, None, None, None, 100))
        if (totals["status"] != "available" or totals["earned"] is not False
                or {row["beneficiary_id"]: row["amount_minor"] for row in totals["items"]} != dict(allocations)):
            raise RuntimeError("The mixed-policy cut did not reconcile the exact hypothetical allocations")
        token = secrets.token_hex(32)
        reader = RecordReader(publication, records, READER, token, comparison_witnesses=witnesses)
        yield reader, publication, records, expected_movements


def run(port, token_file, scratch, postgres, node):
    with review_publication(scratch, postgres, node) as (reader, publication, records, moves):
        states = Counter(record["status"] for record in records)
        print(f"Actual pipeline: {len(records)} observations, {states['pending']} pending, {states['held']} held, "
              f"{moves} shadow movements, no earned points.", flush=True)
        for record in records:
            print(f"Recognition {record['status']}: /contributions/{quote(record['id'], safe='')}", flush=True)

        stopped, withdrew, renew = threading.Event(), threading.Event(), threading.Event()
        signal.signal(signal.SIGTERM, lambda *_: stopped.set())
        signal.signal(signal.SIGUSR1, lambda *_: withdrew.set())
        signal.signal(signal.SIGUSR2, lambda *_: renew.set())
        with ThreadingHTTPServer(("127.0.0.1", port), handler(reader)) as server:
            server.timeout = .25
            with token_file.open("x", encoding="ascii") as output_file:
                token_file.chmod(0o600)
                print(reader.token.decode("ascii"), file=output_file)
            deadline = datetime.now(timezone.utc) + timedelta(seconds=40)
            try:
                while not stopped.is_set():
                    server.handle_request()
                    if withdrew.is_set():
                        publication.withdraw()
                    if (renew.is_set() or datetime.now(timezone.utc) >= deadline) and not publication.withdrawn:
                        if not publication.renew():
                            publication.withdraw()
                        renew.clear()
                        deadline = datetime.now(timezone.utc) + timedelta(seconds=40)
            finally:
                token_file.unlink(missing_ok=True)


if __name__ == "__main__":
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port", type=int, required=True)
    parser.add_argument("--token-file", type=Path, required=True)
    parser.add_argument("--scratch", type=Path, required=True)
    parser.add_argument("--pg-bin", type=Path, required=True)
    parser.add_argument("--node", type=Path, required=True)
    args = parser.parse_args()
    args.scratch.mkdir(mode=0o700)
    run(args.port, args.token_file, args.scratch, args.pg_bin, args.node)
