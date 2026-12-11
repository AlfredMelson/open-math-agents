"""Generate deterministic, wholly synthetic packets for all three programmes."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "universal-evidence-adapter-v2"))
from shadow import PINS, canonical, digest
from snapshots.native import parse_biology_verdict, parse_mathematics_verdict, parse_physics_result


FIXTURES = HERE / "fixtures"
REVIEWED = "5a77c79e50faef9c248f81badf552fb45134ea3a59834a23165af377b6377ec5"
PROGRAMME_COUNTS = {"Mathematics": 4, "Physics": 3, "Biology": 4}


def native_records():
    return json.loads((FIXTURES / "native-records.json").read_bytes())


def fixture_events():
    records = native_records()
    maths = records["mathematics"]
    proof = parse_mathematics_verdict(maths["verdict"], f"{maths['pr']}\n".encode())
    physics = parse_physics_result(records["physics"])
    biology = parse_biology_verdict(records["biology"], "b" * 40)
    shared_artifact = digest(b"synthetic shared artifact")
    biology_artifact = digest(b"synthetic biology artifact")
    maths_filing = "fixture:math:filing"
    physics_filing = "fixture:physics:filing"
    biology_filing = "fixture:bio:filing"

    def record(programme, kind, event_id, payload, evidence):
        return {
            "version": 1, "kind": kind, "id": event_id, "programme": programme,
            "source": {"locator": f"synthetic:{event_id}", "sha256": digest(canonical(evidence))},
            "payload": payload,
        }

    def maths_event(kind, suffix, payload):
        return record("Mathematics", kind, f"fixture:math:{suffix}", payload, maths)

    def physics_event(kind, suffix, payload):
        return record("Physics", kind, f"fixture:physics:{suffix}", payload, records["physics"])

    def biology_event(kind, suffix, payload):
        return record("Biology", kind, f"fixture:bio:{suffix}", payload, records["biology"])

    return [
        maths_event("filing", "filing", {
            "artifact": shared_artifact, "member": proof["member"], "revision": "fixture-math-r1",
            "originalTime": "2020-01-01T00:00:00Z", "clock": "signed-receipt",
        }),
        maths_event("attempt", "attempt", {
            "filing": maths_filing, "outcome": "kernel-accepted", "ceiling": proof["ceiling"],
            "submittedRevision": "fixture-math-r1", "checkedRevision": proof["checkedRevision"],
            "checkedArtifact": proof["checkedArtifact"],
        }),
        maths_event("result", "result", {
            "filing": maths_filing, "status": "accepted", "artifact": shared_artifact,
            "authority": "recorded-trusted-result",
        }),
        maths_event("role", "role", {
            "filing": maths_filing, "account": "fixture-filer", "role": "filer",
        }),
        physics_event("filing", "filing", {
            "artifact": shared_artifact, "revision": "fixture-physics-r1", "problem": physics["problem"],
        }),
        physics_event("custody", "custody", {"filing": physics_filing, "state": "unresolved"}),
        physics_event("relation", "reuse", {"filing": physics_filing, "type": "reuse", "other": maths_filing}),
        biology_event("filing", "filing", {
            "artifact": biology_artifact, "revision": biology["submittedRevision"],
        }),
        biology_event("attempt", "attempt", {"filing": biology_filing, **biology}),
        biology_event("custody", "custody", {"filing": biology_filing, "state": "unresolved"}),
        biology_event("role", "role", {
            "filing": biology_filing, "account": "fixture-collaborator", "role": "coauthor", "status": "disputed",
        }),
    ]


def build(directory):
    events = fixture_events()
    directory.mkdir(parents=True, exist_ok=True)
    snapshots = []
    for programme, pin in PINS.items():
        name = f"{programme.lower()}.json"
        data = canonical({
            "snapshotVersion": 2,
            "programme": programme,
            "producerRevision": pin,
            "events": [event for event in events if event["programme"] == programme],
        }) + b"\n"
        (directory / name).write_bytes(data)
        snapshots.append({"programme": programme, "file": name, "sha256": digest(data)})
    manifest = canonical({"version": 1, "snapshots": snapshots}) + b"\n"
    (directory / "MANIFEST.json").write_bytes(manifest)
    return digest(manifest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    print(build(parser.parse_args().directory))
