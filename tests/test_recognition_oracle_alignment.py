"""Compare independently supplied fixtures to the actual local nonissuing E02 candidate."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import threading
import time


ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("shadow_publication", ROOT / "scripts/recognition-accounting/shadow_publication.py")
shadow = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(shadow)
WRITER = shadow.WRITER
QUOTE = shadow.quote
UNTIL = "2099-01-01T00:00:00Z"
PAST = "2001-01-01T00:00:00Z"
PREFIXES = {"D01", "D02", "D03", "D04", "D06", "D06b", "D07", "D08", "D09", "D17", "I01", "I03",
            "I04", "I05", "I06", "I09", "J01", "J02", "J03", "J04", "J05", "H01", "H05", "H06", "A01",
            "A02", "A03", "A04", "A05", "A08", "A09", "A10", "A11", "A12", "A16", "A17", "A18", "A19", "R01"}
PROXIES = {"D02", "D03", "D07", "D08", "D09", "D17", "I01", "I03", "I04", "I05", "I06", "I09",
           "J01", "J02", "J04", "H01", "H06", "A02", "A03", "A04", "A05", "A16", "R01"}


def digest(value):
    return hashlib.sha256(value.encode()).hexdigest()


def fixture_wire(facts, bindings, *, strict=False):
    rows = {}
    for name, fact in facts.items():
        actors = sorted({bindings[key]["principal"].replace("gh:", "github:") for key in fact["owners"] if key in bindings})
        rows[name] = {"work": fact["work"], "target": fact["scope"].split(":")[0], "kind": fact["kind"], "actors": actors,
                      "unsigned": not fact["verified"], "ineligible": not fact["eligible"],
                      "missingIdentity": not fact["ownership_complete"] or not actors, "strict": strict}
    node = shutil.which("node")
    program = """
        import {readFileSync} from 'node:fs';
        import {evaluateAutomated, factDigest, sha256} from './lib/recognition/automated/evaluate.mjs';
        import {attestAccounting, benchmark, benchmarkPacket, signFixture, trust} from './scripts/recognition-automated/synthetic.mjs';
        const evaluate = packet => {
          const result = evaluateAutomated(packet, trust);
          return {result, payload: JSON.stringify(result.valuation),
                  accountingDigest: packet.accounting ? factDigest(packet.accounting) : null};
        };
        const rows = JSON.parse(readFileSync(0, 'utf8'));
        const rates = {limited:[1000,900], standard:[6000,4800], major:[20000,15000], high:[60000,40000], exceptional:[180000,80000]};
        const cases = Object.fromEntries(Object.entries(rows).map(([name,item]) => {
          const [baseline,candidate] = item.ineligible ? [100,99] : rates[item.kind];
          const body = {...benchmark(baseline, candidate, item.actors), workId: `fixture:${item.work}`,
                        targetId: `fixture:${item.target.toLowerCase()}`};
          if (['batch_alias','receipt_alias'].includes(name)) {
            body.measurements = body.measurements.map(row => ({...row,runId:`fixture:${name}:${row.runId}`}));
          }
          if (name.startsWith('cumulative-')) {
            const suffix = name.slice('cumulative-'.length);
            const phase = suffix.startsWith('a') ? 0 : 1;
            const b = phase ? 4800 : 6000;
            const c = phase ? 3600 : 4800;
            body.baselineArtifactSha256 = sha256(`cumulative-artifact-${phase}`);
            body.candidateArtifactSha256 = sha256(`cumulative-artifact-${phase + 1}`);
            body.measurements = body.measurements.map(row => ({...row, baselineCpuSeconds:b, candidateCpuSeconds:c}));
          }
          if (name === 'reassign') body.candidateArtifactSha256 = sha256('verified correction evidence');
          if (item.strict) body.workId = 'e02:' + sha256(['lts.e02-effect.v1', body.baselineArtifactSha256,
            body.candidateArtifactSha256, body.workloadSha256, body.toolchainSha256, body.protocolSha256].join('\\n'));
          let packet = benchmarkPacket(body);
          if (item.unsigned) packet.source = signFixture('benchmark', body, 'contributor');
          if (item.missingIdentity) delete packet.identity;
          const raw = evaluate(packet);
          if (!raw.result.valuation) return [name, raw];
          const qualified = attestAccounting(packet);
          const semantic = item.strict ? {source: body, sourceDigest: factDigest(qualified.source),
            identityDigest: factDigest(qualified.identity), scopeDigest: qualified.accounting.body.scopeDigest,
            accountingIssuer: qualified.accounting.issuer} : {};
          return [name, {...evaluate(qualified), ...semantic, incomplete: evaluate(attestAccounting(packet,'incomplete')),
                        equivalent: evaluate(attestAccounting(packet,'equivalent')),
                        manualAmount: evaluate({...packet, amountMinor:2000}),
                        manualWeights: evaluate({...packet, weights:[100,0]})}];
        }));
        console.log(JSON.stringify(cases));
    """
    result = subprocess.run([node, "--input-type=module", "-e", program], input=json.dumps(rows), cwd=ROOT, env=shadow.TOOLS,
                            capture_output=True, check=True, text=True, timeout=15)
    return json.loads(result.stdout)


def fetch_journal(db):
    return json.loads(db.psql("-c", f"""
        select coalesce(jsonb_agg(row_data order by seq), '[]'::jsonb) from (
            select m.sequence as seq, jsonb_build_object('event',m.authorization_id,'work',m.work_id,'purpose',m.purpose_id,
                'predecessor',m.previous_movement_digest,'movement',m.digest,'digest',v.digest,'policyRevision',v.facts->>'policyRevision',
                'amount',(v.facts->>'amountMinor')::bigint,'allocation',(
                    select jsonb_object_agg(replace(s->>'beneficiaryId','github:','gh:'),(s->>'minor')::bigint)
                    from jsonb_array_elements(v.facts->'allocations') s), 'postings', coalesce((
                    select jsonb_object_agg(replace(beneficiary_id,'github:','gh:'),delta_minor)
                    from {WRITER}.movement_deltas where movement_digest=m.digest and delta_minor<>0), '{{}}'::jsonb)) as row_data
            from {WRITER}.movements m join {WRITER}.valuations v on v.digest=m.valuation_digest
        ) rows
    """))


def fetch_projection(publication):
    projected = publication.project()
    if projected["status"] != "ok" or not publication.renew():
        raise AssertionError(f"Candidate could not publish an independently reconciled cut: {projected}")
    read = publication.read("leaderboard", (None, None, None, None, 100))
    if read["status"] != "available" or read["earned"]:
        raise AssertionError(f"Expected a nonissuing cut: {read}")
    return {row["beneficiary_id"].replace("github:", "gh:"): row["amount_minor"] for row in read["items"]}


def stage(pub, wire, event, predecessor=None, *, coverage="complete", overlap="clear", expires=UNTIL):
    result_digest = wire["result"]["resultDigest"]
    recorded = pub.record_valuation(wire["payload"], result_digest, predecessor)
    if recorded["status"] not in ("valuation_recorded", "exact_replay", "equivalent_payload"):
        raise AssertionError(recorded)
    if pub.db.strict_semantic:
        pub.bind_effect(result_digest, wire["source"], source_digest=wire["sourceDigest"],
                        identity_digest=wire["identityDigest"], accounting_digest=wire["accountingDigest"],
                        scope_digest=wire["scopeDigest"], accounting_issuer=wire["accountingIssuer"],
                        frontier_digest=wire["frontierDigest"])
    pub.authorize(event, recorded["valuationDigest"], coverage, overlap, expires, predecessor,
                  evidence_digest=wire["accountingDigest"])
    return result_digest


def apply_step(pub, wires, command, legacy, failure):
    name = command["fact"]
    wire = wires[name]
    result = wire["result"]
    is_correction = command["op"] == "correct"
    event = command["event"]
    if "amount" in command or "weights" in command:
        rejected = wire["manualAmount" if "amount" in command else "manualWeights"]["result"]
        return "rejected_schema", rejected["reasons"][0]
    if not result["valuation"]:
        return {"canonical_beneficiary_or_joint_ownership_unresolved": "pending_entitlement",
                "invalid_matched_repeats": "pending_allocation_quantum",
                "unresolved_source_actors": "pending_allocation_quantum" if name == "large_joint" else "pending_entitlement",
                "no_automated_exceptional_rule": "pending_policy", "source_receipt_missing_or_untrusted": "pending_evidence",
                "matched_repeats_below_limited_threshold": "ineligible"}[result["reasons"][0]], result["reasons"][0]
    predecessors = [row for row in fetch_journal(pub.db) if row["work"] == result["valuation"]["workId"]]
    # The SQL wire takes the exact movement digest. Translate the independently supplied revision to that existing row.
    predecessor = (predecessors[command["expected_revision"] - 1]["movement"]
                   if is_correction and len(predecessors) >= command["expected_revision"] else None)
    if name == "bad_correction_work":
        predecessor = fetch_journal(pub.db)[0]["movement"]
    if command["actor"] == "operator":
        try:
            pub.db.psql("-c", f"select {WRITER}.apply_shadow({QUOTE(event)})", user=shadow.READER)
        except subprocess.CalledProcessError as error:
            if "permission denied" not in error.stderr:
                raise
            return "rejected_authority", "reader SQL privilege denied"
        raise AssertionError("Reader unexpectedly obtained runner access")
    if legacy == "compensated":
        stage(pub, {**wire["equivalent"], "payload": wire["payload"]}, event, predecessor, overlap="equivalent")
    elif legacy in {"reserved", "pending", "unknown"} or name == "history_gap":
        stage(pub, wire["incomplete"], event, predecessor, coverage="incomplete", overlap="unknown")
    else:
        try:
            stage(pub, wire, event, predecessor, expires=PAST if legacy is False else UNTIL)
        except subprocess.CalledProcessError as error:
            if "accounting authorization ID has different bound inputs" in error.stderr:
                return "conflict_event_id", "authorization ID bound to different immutable inputs"
            if "scorer correction lacks an exact predecessor" in error.stderr:
                return "conflict_revision", "scorer rejected predecessor belonging to different work"
            raise
    if legacy == "revoked":
        pub.db.call("lts_recognition_shadow_custodian", "lts_recognition_shadow_control", "revoke_authorization",
                    (event, digest("independent fixture authority withdrawn")))
    if failure == "before_commit":
        before = fetch_journal(pub.db)
        raw = pub.db.psql("-c", f"begin; set local role {WRITER}_runner; set local {WRITER}.mode='shadow'; "
                          f"select {WRITER}.apply_shadow({QUOTE(event)}); rollback;")
        assert json.loads(raw)["status"] == "hypothetical_recorded"
        assert before == fetch_journal(pub.db)
        return "interrupted_before_commit", "actual transaction explicitly rolled back after apply"
    try:
        if failure == "lost_ack":
            pub.apply(event)  # Throw away the real bridge response after the database transaction committed.
            assert any(row["event"] == event for row in fetch_journal(pub.db))
            return "ack_lost", "acknowledgement discarded after confirmed commit"
        candidate = pub.apply(event)["status"]
    except subprocess.CalledProcessError as error:
        if "shadow authorization was revoked" in error.stderr:
            return "rejected_authority", "commit trigger rejected revoked authorization"
        raise
    if (not pub.db.strict_semantic and candidate == "movement_conflict"
            and any(row["digest"] == result["resultDigest"] for row in predecessors)):
        return "duplicate_effect", "movement_conflict, same digest already recorded"
    status = {"hypothetical_recorded": "committed", "exact_replay": "duplicate_delivery",
              "movement_conflict": "conflict_revision" if is_correction else "conflict_effect",
              "pending_accounting": "pending_history_or_canonical" if name == "history_gap" else "pending_legacy",
              "prior_equivalent": "blocked_equivalent_compensation", "authorization_stale": "rejected_authority"}
    return status.get(candidate, candidate), candidate


def execute_case(binary, case, wires, actors, *, strict=False):
    with tempfile.TemporaryDirectory(prefix="lts-oracle-", dir="/tmp") as scratch:
        with shadow.ShadowDatabase(binary, scratch, strict_semantic=strict).running() as db:
            scope = {}
            if strict:
                fixture = wires["ordinary"]
                source = fixture["source"]
                context = {key: source[key] for key in ("workloadSha256", "toolchainSha256", "protocolSha256")}
                releases = [source["baselineArtifactSha256"], source["candidateArtifactSha256"]]
                frontier = {"cutDigest": digest("oracle cut " + case["id"]), "targetId": source["targetId"],
                            "purposeId": source["purposeId"], **context, "releases": releases,
                            "accountingScopes": [fixture["scopeDigest"]]}
                wire = json.dumps(["lts.e02-release-frontier.v1", "fixture:oracle-custody", frontier],
                                  sort_keys=True, separators=(",", ":"), ensure_ascii=False)
                scope = {"semantic_frontier_digest": digest(wire), "semantic_frontier_wire": wire}
                # Independently derive the only normalized physical-to-logical mapping in these strict scenarios.
                expected_work = "e02:" + digest("\n".join(["lts.e02-effect.v1", *releases, *context.values()]))
                assert all(row["result"]["valuation"]["workId"] == expected_work for row in wires.values())
            pub = shadow.ShadowPublication(db, digest(case["id"]), actors, **scope)
            if strict:
                wires = {name: {**value, "frontierDigest": scope["semantic_frontier_digest"]} for name, value in wires.items()}
            observed = []
            legacy = None
            for index, step in enumerate(case["steps"], 1):
                if step["type"] == "set":
                    legacy = "revoked" if step["path"][0] == "authorities" else step["value"]
                elif step["type"] == "time":
                    legacy = False  # Translate expiration at oracle now=190 to an already-expired real SQL grant.
                elif step["type"] == "apply":
                    status, raw = apply_step(pub, wires, step["command"], legacy, step.get("failure"))
                    observed.append({"step": index, "status": status, "candidate": raw})
                elif step["type"] == "audit":
                    fetch_projection(pub)
                    observed.append({"step": index, "status": "match", "candidate": "projected and independently reconciled"})
                elif step["type"] != "save":
                    raise AssertionError(step)
            actual = {"id": case["id"], "outcomes": observed, "balances": fetch_projection(pub), "journal": fetch_journal(db)}
            if strict:
                actual["canonical_work"] = expected_work
            return actual


def compare(actual, reference, policy_revision, *, semantic_work_alias=None):
    actual_outcomes = [{"step": row["step"], "status": row["status"]} for row in actual["outcomes"]]
    actual["event_count"] = len(actual["journal"])
    differences = [key for key, got in (("outcomes", actual_outcomes), ("event_count", actual["event_count"]),
                                       ("balances", actual["balances"])) if got != reference[key]]
    candidates = [{**{key: row[key] for key in ("event", "amount", "allocation", "postings")},
                   "work": semantic_work_alias if row["work"] == actual.get("canonical_work")
                   else row["work"].removeprefix("fixture:"),
                   "operation": "correct" if row["predecessor"] else "award"}
                  for row in actual["journal"]]
    oracle = [{**{key: row[key] for key in ("event", "amount", "allocation", "postings", "operation")},
               "work": row["effect"][0]} for row in reference["journal"]]
    if candidates != oracle:
        differences.append("journal overlap fields")
    if any(row["policyRevision"] != policy_revision or row["purpose"] != "e02:checking-efficiency" for row in actual["journal"]):
        differences.append("native policy/purpose binding")
    actual["provenance"] = ("strict semantic writer with pinned synthetic release frontier" if semantic_work_alias
                            else "adapter-translated trust/control" if actual["id"].split("-")[0] in PROXIES
                            else "direct scoring/writer fields")
    actual["differences"] = differences
    actual["reference_outcomes"] = reference["outcomes"]
    return actual


def cumulative(binary, reference_module, environment, wires, actors):
    cases = []
    first = deepcopy(environment["facts"]["ordinary"])
    second = {**first, "scope": "target-A:retained-effect-2"}
    env = deepcopy(environment)
    env["facts"].update({"cumulative-a": first, "cumulative-b": second})
    oracle = reference_module.Oracle(env)
    reference = [oracle.apply({"op": "award", "fact": key, "actor": "worker", "event": key})["status"]
                 for key in ("cumulative-a", "cumulative-b")]
    assert reference == ["committed", "committed"]
    for category, second_key in (("same work key, two effects", "cumulative-b"),
                                 ("verified distinct keys supplied", "cumulative-b-distinct"),
                                 ("incorrectly relabeled duplicate", "cumulative-a-relabeled")):
        with tempfile.TemporaryDirectory(prefix="lts-oracle-", dir="/tmp") as scratch:
            with shadow.ShadowDatabase(binary, scratch).running() as db:
                pub = shadow.ShadowPublication(db, digest(category), actors)
                items = [("cumulative-a", "fixture:first-effect"), (second_key, "fixture:second-event")]
                outcomes = []
                first_movement = None
                for name, event in items:
                    stage(pub, wires[name], event)
                    outcomes.append(pub.apply(event)["status"])
                    if first_movement is None:
                        first_movement = fetch_journal(db)[0]
                journal = fetch_journal(db)
                assert journal[0] == first_movement
                model = reference_module.Oracle(env)
                second_fact = "cumulative-a" if second_key == "cumulative-a-relabeled" else "cumulative-b"
                reference_outcomes = [model.apply({"op": "award", "fact": key, "actor": "worker", "event": event})["status"]
                                      for key, (_, event) in zip(("cumulative-a", second_fact), items)]
                cases.append({"case": category, "outcomes": outcomes, "journal": journal,
                              "balances": fetch_projection(pub), "first_movement_unchanged": True,
                              "oracle_outcomes": reference_outcomes, "oracle_balances": model.projection()["balances"]})
    return cases


def races(binary, wires, actors):
    with tempfile.TemporaryDirectory(prefix="lts-oracle-", dir="/tmp") as scratch:
        with shadow.ShadowDatabase(binary, scratch).running() as db:
            pub = shadow.ShadowPublication(db, digest("competing sessions"), actors)
            event = "fixture:concurrent-replay"
            stage(pub, wires["ordinary"], event)
            locker = subprocess.Popen([db.binary / "psql", "-XqAt", "-h", db.path, "-U", shadow.OWNER,
                                       "-d", shadow.DATABASE, "-v", "ON_ERROR_STOP=1"], env=shadow.TOOLS,
                                      stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            try:
                locker.stdin.write(f"begin; set local role {WRITER}_runner; set local {WRITER}.mode='shadow'; "
                                   f"select {WRITER}.apply_shadow({QUOTE(event)});\n")
                locker.stdin.flush()
                first = json.loads(locker.stdout.readline())["status"]
                assert first == "hypothetical_recorded" and fetch_journal(db) == []
                with ThreadPoolExecutor(max_workers=1) as pool:
                    runner = pool.submit(pub.apply, event)
                    try:
                        deadline = time.monotonic() + 2
                        while time.monotonic() < deadline:
                            if db.psql("-c", "select exists(select from pg_stat_activity where wait_event='advisory' "
                                       "and query like '%apply_shadow%fixture:concurrent-replay%')") == "t":
                                break
                            time.sleep(.025)
                        else:
                            raise AssertionError("Concurrent replay never blocked behind the real writer")
                    finally:
                        locker.stdin.write("commit;\n")
                        locker.stdin.flush()
                    replay = [first, runner.result(timeout=3)["status"]]
            finally:
                locker.communicate("\\q\n", timeout=3)
            barrier = threading.Barrier(2, timeout=5)

            def apply(event_id):
                barrier.wait()
                return pub.apply(event_id)["status"]

            opening = fetch_journal(db)[0]["movement"]
            stage(pub, wires["reassign"], "fixture:first-correction", opening)
            stage(pub, wires["revalue"], "fixture:second-correction", opening)
            with ThreadPoolExecutor(max_workers=2) as pool:
                corrections = list(pool.map(apply, ["fixture:first-correction", "fixture:second-correction"]))
            return {"same_delivery": replay, "same_delivery_advisory_wait_observed": True,
                    "conflicting_corrections": corrections,
                    "journal": fetch_journal(db), "balances": fetch_projection(pub)}


def policy_revision_probe(binary, wires, actors, environment, case, oracle_run):
    with tempfile.TemporaryDirectory(prefix="lts-oracle-", dir="/tmp") as scratch:
        with shadow.ShadowDatabase(binary, scratch).running() as db:
            pub = shadow.ShadowPublication(db, digest("fixture policy version cut"), actors)
            opening = wires["ordinary"]
            stage(pub, opening, "e-ordinary")
            initial = pub.apply("e-ordinary")["status"]
            approved = fetch_projection(pub)
            synthetic = environment["policies"][1]
            revision, rate = synthetic["version"].lower(), synthetic["rates"]["standard"]
            policy_digest = digest(json.dumps(synthetic, sort_keys=True))
            value = opening["result"]["valuation"]
            db.psql("-c", f"insert into {WRITER}.policies values ({QUOTE(value['policyId'])}, {QUOTE(revision)}, "
                          f"{QUOTE(policy_digest)}, {QUOTE(value['ruleId'])}, 'substantive', {rate})")
            replacement_outcomes = []
            for work, event in ((value["workId"], "e-policy_changed_alias"), ("fixture:new-policy-work", "e-new_policy_work")):
                payload = {**value, "workId": work, "policyRevision": revision, "policyDigest": policy_digest,
                           "amountMinor": rate, "evidenceDigest": digest(f"synthetic second revision: {work}")}
                actor = value["allocations"][0]["beneficiaryId"]
                entitlement = digest(json.dumps([work, value["purposeId"], actor], separators=(",", ":")))
                payload["allocations"] = [{"beneficiaryId": actor, "minor": rate, "entitlementId": entitlement}]
                raw = json.dumps(payload, separators=(",", ":"))
                synthetic_wire = {"payload": raw, "result": {"resultDigest": digest(raw)},
                                  "accountingDigest": digest("synthetic v2 accounting authority for SQL probe")}
                stage(pub, synthetic_wire, event)
                replacement_outcomes.append(pub.apply(event)["status"])
            projected = pub.project()
            renewed = pub.renew()
            return {"fixture": case["id"], "initial": initial, "new_version_outcomes": replacement_outcomes,
                    "journal": fetch_journal(db), "projected": projected["projected"], "cut_renewed": renewed,
                    "prior_published_totals": approved, "publication_after_renewal": pub.read("leaderboard", (None, None, None, None, 100)),
                    "oracle": oracle_run(case, capture=True), "synthetic_sql_only": True}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--oracle", type=Path, required=True)
    cli.add_argument("--postgres", type=Path, required=True)
    cli.add_argument("--output", type=Path)
    cli.add_argument("--strict-alias-only", action="store_true", help="Run the strict alias case and both negative controls")
    args = cli.parse_args()
    assert (args.oracle / "README.md").is_file()
    spec = json.loads((args.oracle / "fixtures.json").read_bytes())
    env = spec["environment"]
    selected = [case for case in spec["cases"] if case["id"].split("-")[0] in PREFIXES]
    facts = deepcopy(env["facts"])
    facts.update({name: {**facts["ordinary"], "work": work} for name, work in (
        ("cumulative-a", "work-1"), ("cumulative-b", "work-1"), ("cumulative-b-distinct", "work-1-effect-2"),
        ("cumulative-a-relabeled", "work-1-falsely-relabeled"),
    )})
    wires = None if args.strict_alias_only else fixture_wire(facts, env["bindings"])
    actors = {binding["principal"].replace("gh:", "github:") for binding in env["bindings"].values()}
    postgres_version = subprocess.run([args.postgres / "postgres", "--version"], check=True, capture_output=True, text=True).stdout.strip()
    assert postgres_version.startswith("postgres (PostgreSQL) 16.")
    strict_selected = [case for case in selected if case["id"].split("-")[0] in {"D03", "D06", "D06b"}]
    strict_names = {step["command"]["fact"] for case in strict_selected for step in case["steps"]}
    strict_wires = fixture_wire({name: facts[name] for name in sorted(strict_names)}, env["bindings"], strict=True)
    strict_actual = [execute_case(args.postgres, case, strict_wires, actors, strict=True) for case in strict_selected]
    actual = []
    race = None
    if not args.strict_alias_only:
        for case in selected:
            actual.append(execute_case(args.postgres, case, wires, actors))
            print(case["id"], len(actual[-1]["journal"]), file=sys.stderr)
        race = races(args.postgres, wires, actors)
    # Compute expected outputs with the independent oracle only after collecting candidate outcomes.
    sys.path.insert(0, str(args.oracle.resolve()))
    import accounting_oracle
    import run_fixtures

    policy_revision = json.loads(shadow.POLICY_PATH.read_bytes())["policyRevision"]
    rows = [compare(row, run_fixtures.run(case, capture=True), policy_revision) for row, case in zip(actual, selected)]
    strict_rows = [compare(row, run_fixtures.run(case, capture=True), policy_revision,
                           semantic_work_alias=facts["ordinary"]["work"])
                   for row, case in zip(strict_actual, strict_selected)]
    result = {
        "postgres": postgres_version,
        "oracle_inputs": {name: hashlib.sha256((args.oracle / name).read_bytes()).hexdigest()
                          for name in ("fixtures.json", "accounting_oracle.py", "run_fixtures.py")},
        "candidate_cases": rows,
        "strict_semantic_cases": strict_rows,
        "unmapped": [case["id"] for case in spec["cases"] if case not in selected],
        "not_run": ["compatibility comparison", "races", "cumulative", "policy revision"] if args.strict_alias_only else [],
        "common_fields_only": True, "earned": False,
    }
    if not args.strict_alias_only:
        result.update(races=race, cumulative=cumulative(args.postgres, accounting_oracle, env, wires, actors),
                      separate_policy_probe=policy_revision_probe(args.postgres, wires, actors, env,
                          next(case for case in spec["cases"] if case["id"].startswith("H03-")), run_fixtures.run))
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")

    def summarize(comparisons):
        return {"compared": len(comparisons), "matching": sum(not row["differences"] for row in comparisons),
                "differences": {row["id"]: row["differences"] for row in comparisons if row["differences"]}}

    print(json.dumps({"postgres": postgres_version, "compatibility": summarize(rows),
                      "strict_semantic": summarize(strict_rows), "unmapped": len(result["unmapped"]),
                      "not_run": result["not_run"]}, indent=2))
    if any(row["differences"] for row in strict_rows):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
