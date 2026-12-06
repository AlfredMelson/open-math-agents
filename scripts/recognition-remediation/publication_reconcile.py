"""Verify an incremental publication cut against authenticated journal chains."""

import hashlib
import importlib.util
import json
import re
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


MATHEMATICAL_PURPOSE = "mathematical:verified-impact"
MATHEMATICAL_POLICY = "lts-mathematical-valuation"
MATHEMATICAL_RULE = "mathematical-verified-units-v1"
ORDINARY_BANDS = {"limited": 50, "substantive": 300, "material": 1000, "major": 2000}


def compact_hash(value):
    return digest(json.dumps(value, separators=(",", ":"), sort_keys=True, ensure_ascii=True))


def mathematical_amount(row, value, mathematical_policies):
    require((value["purposeId"], value["policyId"], value["ruleId"]) ==
            (MATHEMATICAL_PURPOSE, MATHEMATICAL_POLICY, MATHEMATICAL_RULE), "unrecognized mathematical award route")
    require(value["policyDigest"] in mathematical_policies, "unapproved mathematical valuation")
    contract, approval = mathematical_policies[value["policyDigest"]]
    custody = row.get("mathematical")
    require(isinstance(custody, dict) and custody["approvalDigest"] == approval,
            "missing independently retained mathematical authorization")
    decision = trc1.independent.exact_json(custody["decision"])
    decision_digest = digest(custody["decision"])
    require(custody["decisionDigest"] == decision_digest and
            decision["schema"] == "lts.mathematical-valuation-decision.v1" and
            (decision["policyDigest"], decision["policyRevision"], decision["registryDigest"], decision["workId"],
             decision["purposeId"]) == (value["policyDigest"], contract["revision"], contract["domainDigest"],
                                       value["workId"], MATHEMATICAL_PURPOSE), "wrong mathematical decision binding")
    require(all(trc1.independent.SHA256.fullmatch(decision[field]) for field in
                ("scopeDigest", "comparisonDigest", "selectionDigest", "scoreEvidenceDigest"))
            and value["workId"] == "mathematical:" + compact_hash(["lts.mathematical-effect.v1", decision["scopeDigest"]]),
            "invalid mathematical scope")
    require(trc1.independent.SHA256.fullmatch(custody["identityDigest"])
            and trc1.independent.SHA256.fullmatch(custody["accountingScopeDigest"])
            and trc1.independent.IDENTITY.fullmatch(custody["accountingIssuer"])
            and value["evidenceDigest"] == compact_hash([decision_digest, custody["identityDigest"]]),
            "mathematical valuation lacks exact identity and accounting custody")
    beneficiaries = [share["beneficiaryId"] for share in value["allocations"]]
    require(beneficiaries == custody["beneficiaries"] and
            all(re.fullmatch(r"github:[1-9][0-9]{0,19}", actor) and int(actor[7:]) <= 18446744073709551615
                for actor in beneficiaries), "mathematical beneficiaries differ from custody")
    expected = {"disposition": "clear", "evidenceDigest": value["evidenceDigest"], "policyDigest": value["policyDigest"],
                "purposeId": MATHEMATICAL_PURPOSE, "resultDigest": row["valuation_digest"],
                "scopeDigest": custody["accountingScopeDigest"], "workId": value["workId"]}
    require(row["authorization"]["evidence_digest"] ==
            compact_hash(["lts.automated-fact.v1", custody["accountingIssuer"], "accounting", expected]),
            "mathematical accounting authorization bytes changed")
    count = decision["impactUnits"]
    require(type(count) is int and 1 <= count <= 64, "invalid qualified comparison count")
    rule = next((item for item in contract["rules"] if item["route"] == decision["route"]), None)
    require(rule is not None, "missing mathematical route")
    if count >= rule["exceptionalFrom"]:
        rate = rule.get("exceptionalRateMinor")
        require(type(rate) is int and rate > 0, "unapproved mathematical exceptional conversion")
        band, amount = "exceptional", 2000 + (count - rule["exceptionalFrom"] + 1) * rate
    else:
        threshold = max((item for item in rule["thresholds"] if item["minimum"] <= count),
                        key=lambda item: item["minimum"], default=None)
        require(threshold is not None and threshold["band"] in ORDINARY_BANDS, "unapproved mathematical threshold")
        band, amount = threshold["band"], ORDINARY_BANDS[threshold["band"]]
    require(value["band"] == band and amount <= 9007199254740991, "wrong mathematical band or range")
    return amount


def verify(cut, base, sources, activity, policies, *, mathematical_policies=None):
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
    math_validator = (lambda row, value: mathematical_amount(row, value, mathematical_policies)) if mathematical_policies else None
    expected = trc1.independent.reconcile(sources, policies, mathematical_amount=math_validator)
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
