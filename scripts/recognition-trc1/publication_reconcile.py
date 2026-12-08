"""Verify an immutable local publication cut against raw authorized journal data."""

import hashlib
import importlib.util
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "scripts/recognition-qualification/reconcile.py"
SPEC = importlib.util.spec_from_file_location("qualification_reconciler", SOURCE)
independent = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(independent)


def line_digest(lines):
    digest = hashlib.sha256()
    for line in lines:
        digest.update((line + "\n").encode())
    return digest.hexdigest()


def compare_members(cut, actual, expected):
    actual, expected = list(actual), list(expected)
    independent.require(actual == expected, "exported cut members differ from authoritative journal")
    independent.require(len(expected) == cut["member_count"], "cut membership count differs")
    member_digest = line_digest(f"{sequence}:{digest}" for sequence, digest in expected)
    independent.require(member_digest == cut["member_digest"], "cut membership digest differs")
    return member_digest


def verify(cut, source_rows, members, activity, totals, policies):
    """Return a receipt digest after exact membership, activity and totals checks."""
    expected = independent.reconcile(source_rows, policies)
    authoritative = [(row["sequence"], row["movement_digest"]) for row in source_rows]
    member_digest = compare_members(cut, members, authoritative)
    # A missing authorization timestamp may be handled by the legacy reconciler, but is
    # outside the publication contract because every retained member has an outbox row.
    independent.require(all(row["expiry_passed_at_recording"] is False for row in source_rows),
                        "missing or expired recording authorization")
    independent.require(all(json.loads(row["payload"])["policyDigest"] == cut["policy_digest"]
                            for row in source_rows), "cut member has an unauthorized policy")
    independent.require(all(row["delta_minor"] for row in activity)
                        and all(row["amount_minor"] > 0 for row in totals), "invalid projected amount")
    independent.compare_projection(expected, activity, totals)
    facts = [
        "lts-recognition-snapshot-receipt-v1", cut["generation"], cut["epoch"], cut["scope_digest"],
        cut["policy_digest"], cut["projection_revision"], cut["captured_at"], len(authoritative), member_digest,
        line_digest(f"{seq}:{actor}:{delta}" for (seq, actor), delta in sorted(expected["activity"].items())),
        line_digest(f"{actor}:{amount}" for actor, amount in sorted(expected["balances"].items())),
    ]
    return hashlib.sha256(json.dumps(facts, separators=(",", ":"), ensure_ascii=True).encode()).hexdigest()
