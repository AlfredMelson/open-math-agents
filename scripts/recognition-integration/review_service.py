"""Run an isolated evidence-to-native-publication review against the actual components."""

import argparse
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

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "scripts" / p) for p in ("recognition-accounting", "recognition-publication")]
from records import RecordReader, encode, handler
from shadow_publication import READER, ShadowDatabase


def run(port, token_file, scratch, postgres, node):
    # The processor runs with no upstream credentials and no runtime source requests.
    output = subprocess.run([node, ROOT / "scripts/recognition-integration/evidence.mjs", scratch / "evidence.sqlite"],
                            check=True, capture_output=True, text=True, timeout=15, cwd=ROOT,
                            env={"PATH": os.defpath})
    scenario = json.loads(output.stdout)
    manifest = hashlib.sha256(encode(scenario["records"]).encode()).hexdigest()
    from shadow_publication import ShadowPublication
    with ShadowDatabase(postgres, scratch).running() as database:
        publication = ShadowPublication(database, manifest, scenario["actorIds"])
        moves = 0
        for index, write in enumerate(scenario["writes"]):
            recorded = publication.record_valuation(write["payload"], write["digest"])
            if recorded["status"] != "valuation_recorded":
                raise RuntimeError("The journal refused the actual scoring wire")
            if write["accountingEvidence"] is None:
                continue
            assert index == 0
            authorization_id = "fixture:integrated-" + write["digest"]
            expires = (datetime.now(timezone.utc) + timedelta(minutes=5)).isoformat()
            grant = publication.authorize(authorization_id, write["digest"], "complete", "clear", expires,
                                          evidence_digest=write["accountingEvidence"])
            result = publication.apply(authorization_id)
            if grant["status"] != "authorization_recorded" or result["status"] != "hypothetical_recorded":
                raise RuntimeError("Expected the independently bound hypothetical movement")
            moves += 1
        projection = publication.project()
        if projection["status"] != "ok" or projection["projected"] != moves:
            raise RuntimeError("The transactional outbox did not produce the expected movement count")
        token = secrets.token_hex(32)
        reader = RecordReader(publication, scenario["records"], READER, token)
        if not publication.renew():
            raise RuntimeError("The independent reconciler refused the initial cut")
        totals = publication.read("leaderboard", (None, None, None, None, 10))
        if totals["status"] != "available" or sorted(row["amount_minor"] for row in totals["items"]) != [150, 150]:
            raise RuntimeError("Expected exactly two 1.50 hypothetical allocations after reconciliation")
        print("Actual pipeline: 3 observations, 1 pending, 1 held, 1 shadow movement, 2 allocations, no earned points.", flush=True)

        stopped, withdrew, renew = threading.Event(), threading.Event(), threading.Event()
        signal.signal(signal.SIGTERM, lambda *_: stopped.set())
        signal.signal(signal.SIGUSR1, lambda *_: withdrew.set())
        signal.signal(signal.SIGUSR2, lambda *_: renew.set())
        with ThreadingHTTPServer(("127.0.0.1", port), handler(reader)) as server:
            server.timeout = .25
            with token_file.open("x", encoding="ascii") as output_file:
                token_file.chmod(0o600)
                print(token, file=output_file)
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
