"""Measure one local synthetic replay. Results are printed to stdout."""

import argparse
from contextlib import closing
import json
from pathlib import Path
import resource
import sqlite3
import sys
import tempfile
import time

from build_fixtures import FIXTURES, REVIEWED
from shadow import apply, canonical, decode, digest, open_shadow, packets, reconcile


def trial(path, size):
    base = list(packets(FIXTURES / "packets" / "MANIFEST.json", REVIEWED))
    groups = {programme: list(rows.values()) for _, programme, rows in base}
    if size:
        events = [(programme, row) for programme, rows in groups.items() for row in rows]
        groups = {}
        for index in range(size):
            group, position = divmod(index, len(events))
            programme, row = events[position]
            payload = dict(row["payload"])
            for field in ("filing", "other"):
                if payload.get(field):
                    payload[field] = f"bench:{group}:{payload[field]}"
            item = row | {"id": f"bench:{group}:{row['id']}", "payload": payload}
            groups.setdefault(programme, []).append(item)
    encoded = [
        (programme, canonical({"snapshotVersion": 1, "programme": programme, "events": rows}))
        for programme, rows in groups.items()
    ]
    started, cpu_started = time.perf_counter(), time.process_time()
    verified = [(digest(raw), programme, decode(raw, programme)) for programme, raw in encoded]
    with closing(open_shadow(path)) as db:
        inserted = sum(apply(db, *packet) for packet in verified)
        ingest_seconds = time.perf_counter() - started
        cpu_seconds = time.process_time() - cpu_started
        retry_started = time.perf_counter()
        retry = sum(apply(db, *packet) for packet in verified)
        retry_seconds = time.perf_counter() - retry_started
        check_started = time.perf_counter()
        checked = reconcile(db, verified)
        reconcile_seconds = time.perf_counter() - check_started
    if not checked["complete"] or retry:
        raise ValueError("synthetic replay failed to reconcile")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return {
        "scope": "synthetic offline replay",
        "python": sys.version.split()[0],
        "sqlite": sqlite3.sqlite_version,
        "events": inserted,
        "eventsPerSecond": inserted / ingest_seconds,
        "ingestSeconds": ingest_seconds,
        "cpuSeconds": cpu_seconds,
        "retrySeconds": retry_seconds,
        "retryInserted": retry,
        "reconcileSeconds": reconcile_seconds,
        "peakRSSBytes": rss if sys.platform == "darwin" else 1024 * rss,
        "sqliteBytes": path.stat().st_size,
        "payloadBytes": sum(len(raw) for _, raw in encoded),
        "networkTransferExercised": False,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--events", type=int, default=0, help="0 uses the base fixture, otherwise replicate to this count")
    arguments = parser.parse_args()
    if arguments.events < 0:
        parser.error("--events must be nonnegative")
    with tempfile.TemporaryDirectory(prefix="v2-synthetic-measure-") as directory:
        print(json.dumps(trial(Path(directory) / "shadow.sqlite", arguments.events), indent=2, sort_keys=True))
