"""Reconcile a consistent local shadow export without using the SQL delta view."""

import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


IDENTITY = re.compile(r"[a-z0-9][a-z0-9_.:-]{0,159}")
SHA256 = re.compile(r"[a-f0-9]{64}")
E02_PURPOSE = "e02:checking-efficiency"
E02_RULE = "E02-matched-cpu-v1"


class ReconciliationError(ValueError):
    pass


def require(check, reason):
    if not check:
        raise ReconciliationError(reason)


def hash_text(text):
    return sha256(text.encode("utf-8")).hexdigest()


def exact_json(text):
    def unique_fields(items):
        require(len(items) == len({key for key, _value in items}), "duplicate JSON field")
        return dict(items)

    return json.loads(text, object_pairs_hook=unique_fields)


def reconcile(movements, policies, *, mathematical_amount=None):
    """Derive heads and activity from authoritative movement and raw valuation bytes."""
    roots, heads, acknowledgments = {}, {}, set()
    activity, balances = {}, defaultdict(int)
    previous_sequence = 0
    for row in movements:
        sequence = row["sequence"]
        require(type(sequence) is int and sequence > previous_sequence, "out-of-order movement export")
        previous_sequence = sequence
        movement, parent = row["movement_digest"], row["previous_movement_digest"]
        result_digest, auth = row["valuation_digest"], row["authorization"]
        require(SHA256.fullmatch(result_digest) and hash_text(row["payload"]) == result_digest,
                "authoritative valuation bytes changed")
        expected_movement = hash_text(json.dumps(["automated-shadow-v1", auth["id"], result_digest, parent]))
        require(movement == expected_movement, "movement digest mismatch")
        require(auth["id"] not in acknowledgments and auth["valuation_digest"] == result_digest
                and auth["previous_movement_digest"] == parent and row["scorer_previous"] == parent,
                "authorization or predecessor mismatch")
        require(auth["coverage"] == "complete" and auth["overlap"] == "clear"
                and SHA256.fullmatch(auth["evidence_digest"]), "incomplete recorded accounting")
        if row.get("expiry_passed_at_recording") is not None:
            require(row["expiry_passed_at_recording"] is False, "expired at recorded movement time")
        acknowledgments.add(auth["id"])
        payload = exact_json(row["payload"])
        require(set(payload) == {"policyId", "policyRevision", "policyDigest", "evidenceDigest", "ruleId",
                                 "workId", "purposeId", "band", "amountMinor", "allocations"},
                "invalid published valuation shape")
        key = (payload["workId"], payload["purposeId"])
        require(all(IDENTITY.fullmatch(value) for value in key) and key == (row["work_id"], row["purpose_id"]),
                "work or purpose mismatch")
        policy = tuple(payload[field] for field in ("policyId", "policyRevision", "policyDigest", "ruleId"))
        require(policy in policies, "unrecognized policy or rule")
        require(SHA256.fullmatch(payload["evidenceDigest"]), "invalid source evidence digest")
        if key[1] == E02_PURPOSE and policy[-1] == E02_RULE:
            expected_amount = policies[policy].get(payload["band"])
        else:
            require(mathematical_amount is not None, "work or purpose mismatch")
            expected_amount = mathematical_amount(row, payload)
        minor = payload["amountMinor"]
        require(type(minor) is int and minor > 0 and expected_amount == minor,
                "band amount does not match the sealed schedule")

        measured = payload["allocations"]
        require(isinstance(measured, list) and 1 <= len(measured) <= 50, "invalid beneficiary set")
        amounts = {}
        base, remainder = divmod(minor, len(measured))
        ids = [row["beneficiaryId"] for row in measured]
        require(ids == sorted(set(ids)), "duplicate or unordered beneficiaries")
        for index, share in enumerate(measured):
            beneficiary = share["beneficiaryId"]
            require(set(share) == {"beneficiaryId", "entitlementId", "minor"} and IDENTITY.fullmatch(beneficiary),
                    "invalid allocation shape")
            entitlement = hash_text(json.dumps([*key, beneficiary], separators=(",", ":")))
            require(share["entitlementId"] == entitlement and type(share["minor"]) is int
                    and share["minor"] > 0 and share["minor"] == base + (index < remainder),
                    "wrong entitlement, split or rounding")
            amounts[beneficiary] = share["minor"]
        require(sum(amounts.values()) == minor, "nonconserving pool")

        previous = heads.get(key)
        if previous is None:
            require(parent is None, "correction lacks an opening movement")
            roots[key] = {"totalMinor": minor, "beneficiaries": amounts}
            old_amounts = {}
        else:
            require(parent == previous["digest"] and policy == previous["policy"]
                    and payload["evidenceDigest"] != previous["evidence"], "wrong correction scope, version or evidence")
            old_amounts = previous["beneficiaries"]
        heads[key] = {"digest": movement, "policy": policy, "evidence": payload["evidenceDigest"],
                      "totalMinor": minor, "beneficiaries": amounts}
        for beneficiary in set(amounts) | set(old_amounts):
            delta = amounts.get(beneficiary, 0) - old_amounts.get(beneficiary, 0)
            if delta:
                activity[(sequence, beneficiary)] = delta
                balances[beneficiary] += delta

    balances = {beneficiary: minor for beneficiary, minor in balances.items() if minor}
    require(all(minor > 0 for minor in balances.values()), "negative closing balance")
    require(sum(balances.values()) == sum(head["totalMinor"] for head in heads.values()), "closing conservation mismatch")
    return {"opening": roots, "heads": heads, "activity": activity, "balances": balances,
            "movementCount": len(acknowledgments), "scope": "disposable-shadow-only", "earned": False}


def compare_projection(expected, activity_rows, totals_rows):
    actual_activity = {(row["movement_sequence"], row["beneficiary_id"]): row["delta_minor"] for row in activity_rows}
    actual_totals = {row["beneficiary_id"]: row["amount_minor"] for row in totals_rows}
    require(len(actual_activity) == len(activity_rows) and len(actual_totals) == len(totals_rows),
            "duplicate projected fact")
    require({key: value for key, value in actual_activity.items() if value} == expected["activity"],
            "projected movement activity differs from independent replay")
    require({key: value for key, value in actual_totals.items() if value} == expected["balances"],
            "projected beneficiary totals differ from independent replay")


def local_policies(path):
    raw = Path(path).read_bytes()
    policy = json.loads(raw)
    require(policy["mode"] == "local-shadow-only" and policy["issuanceEnabled"] is False, "expected shadow policy")
    policy_id = (policy["policyId"], policy["policyRevision"], sha256(raw).hexdigest(),
                 policy["rules"]["checkingEfficiency"]["id"])
    return {policy_id: policy["bands"]}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("policy")
    cli.add_argument("movements_jsonl")
    cli.add_argument("--projection-json")
    args = cli.parse_args()
    with Path(args.movements_jsonl).open() as source:
        expected = reconcile((exact_json(line) for line in source if line.strip()), local_policies(args.policy))
    if args.projection_json:
        projection = exact_json(Path(args.projection_json).read_text())
        compare_projection(expected, projection["activity"], projection["totals"])
    print(json.dumps({key: expected[key] for key in ["scope", "earned", "movementCount", "balances"]}, sort_keys=True))
