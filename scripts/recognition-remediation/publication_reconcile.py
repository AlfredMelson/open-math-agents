"""Verify an incremental publication cut against authenticated journal chains."""

import hashlib
import importlib.util
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("trc1_publication_reconcile",
    ROOT / "scripts/recognition-trc1/publication_reconcile.py")
trc1 = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(trc1)
require = trc1.independent.require


def digest(value):
    return hashlib.sha256(value.encode()).hexdigest()


def membership_commitment(base_digest, new_count, delta_digest):
    if base_digest is None:
        return delta_digest
    if new_count == 0:
        return base_digest
    return digest(f"{base_digest}:{new_count}:{delta_digest}")


def policy_set_digest(anchor, approved):
    return digest("\n".join(("lts-publication-policy-set-v1", anchor, *sorted(approved))))


def verify(cut, base, sources, activity, policies):
    base_count = base["member_count"] if base else 0
    base_digest = base["member_digest"] if base else None
    require(cut["base_generation"] == (base["generation"] if base else None), "wrong base generation")
    require(cut["base_revision"] == (base["through_revision"] if base else 0), "wrong base revision")
    require(not base or (cut["epoch"], cut["scope_digest"], cut["policy_digest"]) ==
            (base["epoch"], base["scope_digest"], base["policy_digest"]), "wrong cut scope")
    anchor = cut["policy_digest"]
    approved = {policy[2] for policy in policies}
    policy_set = cut.get("policy_set_digest")
    require(anchor in approved and (policy_set is None and approved == {anchor}
            or 2 <= len(approved) <= 16 and policy_set == policy_set_digest(anchor, approved)),
            "unauthorized publication policy set")
    require(not base or base.get("policy_set_digest") == policy_set, "wrong cut policy set")
    expected = trc1.independent.reconcile(sources, policies)
    require(all(row["expiry_passed_at_recording"] is False
                and json.loads(row["payload"])["policyDigest"] in approved for row in sources),
            "unauthorized recording or policy")
    new = {row["sequence"]: row["movement_digest"] for row in sources if row["member_of_delta"]}
    new_digest = trc1.line_digest(f"{seq}:{digest}" for seq, digest in sorted(new.items()))
    require(cut["new_count"] == len(new) and cut["delta_digest"] == new_digest, "delta membership differs")
    require(cut["member_count"] == base_count + len(new) and
            cut["member_digest"] == membership_commitment(base_digest, len(new), new_digest),
            "membership commitment differs")
    expected_delta = {key: value for key, value in expected["activity"].items() if key[0] in new}
    actual = {(row["movement_sequence"], row["beneficiary_id"]): row["delta_minor"] for row in activity}
    require(len(actual) == len(activity) and actual == expected_delta, "projected delta differs")
    activity_digest = trc1.line_digest(f"{seq}:{actor}:{delta}" for (seq, actor), delta in sorted(actual.items()))
    receipt = digest(json.dumps(["lts-recognition-delta-receipt-v1", cut, activity_digest],
                                sort_keys=True, separators=(",", ":"), ensure_ascii=True))
    return receipt, activity_digest
