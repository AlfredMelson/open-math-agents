"""Decode selected native administrative records after custody verification."""

from datetime import date
import re


MATH_FOLDERS = {"proof": "proofs", "reduction": "reductions", "statement": "statements"}
PHYSICS_OUTCOMES = {
    "lean": {"proved", "disproved"},
    "certified": {"certified"},
    "reproducible": {"reproduced"},
    "review": {"reviewed"},
}


def parse_mathematics_verdict(verdict, pr_file):
    """Project a verified verdict archive's JSON and literal PR number file."""
    if not isinstance(pr_file, bytes) or not re.fullmatch(rb"[1-9][0-9]{0,11}\n?", pr_file):
        raise ValueError("invalid Mathematics PR file")
    if not isinstance(verdict, dict) or verdict.get("verdict") not in ("accepted", "rejected", "fault"):
        raise ValueError("invalid Mathematics verdict")
    outcome = verdict["verdict"]
    member = verdict.get("file")
    kind = verdict.get("type")
    if member is not None or kind is not None:
        folder = MATH_FOLDERS.get(kind) if isinstance(kind, str) else None
        if not folder or not isinstance(member, str) or not re.fullmatch(fr"{folder}/[A-Za-z0-9_.-]+\.lean", member):
            raise ValueError("invalid Mathematics verdict member")
    ceiling = "checker-reported-disposition"
    if outcome == "accepted":
        if verdict.get("ok") is not True or member is None:
            raise ValueError("Mathematics acceptance lacks a successful member verdict")
        ceiling = ("checker-reported-statement-compile" if kind == "statement"
                   else "checker-reported-kernel-acceptance")
    return {"pr": int(pr_file), "member": member, "memberKind": kind, "outcome": outcome,
            "ceiling": ceiling, "checkedRevision": None, "checkedArtifact": None}


def parse_physics_result(row):
    """Project one maintainer result row from a verified register."""
    if not isinstance(row, dict):
        raise ValueError("invalid Physics result row")
    problem, pr = row.get("problem"), row.get("pr")
    contract, outcome = row.get("verify"), row.get("outcome")
    if not isinstance(problem, str) or not re.fullmatch(r"[a-z0-9][a-z0-9-]*", problem):
        raise ValueError("invalid Physics problem")
    if type(pr) is not int or pr <= 0:
        raise ValueError("invalid Physics PR number")
    if (not isinstance(contract, str) or not isinstance(outcome, str)
            or outcome not in PHYSICS_OUTCOMES.get(contract, ())):
        raise ValueError("invalid Physics contract and outcome")
    authors = row.get("by")
    if not isinstance(authors, list) or not authors or any(
        not isinstance(author, str) or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9-]{0,38}", author)
        for author in authors
    ):
        raise ValueError("invalid Physics attribution")
    recorded_date = row.get("date")
    if not isinstance(recorded_date, str) or date.fromisoformat(recorded_date).isoformat() != recorded_date:
        raise ValueError("invalid Physics result date")
    summary = row.get("summary")
    if not isinstance(summary, str) or not (5 <= len(summary) <= 300) or len(summary.splitlines()) != 1:
        raise ValueError("invalid Physics result summary")
    signed_off = row.get("signed_off", False)
    if type(signed_off) is not bool or (signed_off and contract == "reproducible"):
        raise ValueError("invalid Physics sign-off")
    return {"pr": pr, "problem": problem, "contract": contract, "outcome": outcome,
            "by": list(authors), "recordedDate": recorded_date, "signedOff": signed_off,
            "ceiling": "maintainer-recorded-result", "checkedRevision": None, "checkedArtifact": None}


def parse_biology_verdict(verdict, expected_head):
    """Project the certified checker artifact's administrative disposition."""
    if not isinstance(verdict, dict) or not isinstance(expected_head, str) or not re.fullmatch(r"[0-9a-f]{40}", expected_head):
        raise ValueError("invalid Biology verdict or expected head")
    if verdict.get("head_sha") != expected_head:
        raise ValueError("Biology verdict head mismatch")
    if verdict.get("contract") != "certified" or verdict.get("verdict") not in ("reproducible", "needs_review"):
        raise ValueError("unsupported Biology verdict scope")
    for field in ("problem", "dir", "author", "reason"):
        if not isinstance(verdict.get(field), str) or (field != "reason" and not verdict[field]):
            raise ValueError("invalid Biology verdict field")
    outcome = verdict["verdict"]
    ceiling = ("workflow-reported-reproducibility" if outcome == "reproducible"
               else "workflow-reported-review-needed")
    return {"submittedRevision": expected_head, "contract": "certified", "outcome": outcome,
            "ceiling": ceiling, "checkedRevision": None, "checkedArtifact": None}
