import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { generateKeyPairSync } from "node:crypto";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { evaluateAutomated, factDigest, sha256, signedFact } from "../lib/recognition/automated/evaluate.mjs";
import * as processing from "../lib/recognition/processing/processor.mjs";
import { signEffectMapping, signReviewPermit } from "../lib/recognition/processing/cut.mjs";
import { attestAccounting, benchmark, benchmarkPacket, signFixture, trust } from "../scripts/recognition-automated/synthetic.mjs";
import test from "node:test";

// The scenario assigns effect identity independently of submission location and delivery order.
// A and B affect the same target. B is measured from A's resulting artifact.
const definedEffects = [
  { name: "ordinary", target: "one-target", effect: "first-retained-effect", baseline: 6000, candidate: 4800,
    from: "artifact-before", to: "artifact-after-a", owners: ["owner-100", "owner-200"] },
  { name: "batch-alias", target: "one-target", effect: "first-retained-effect", baseline: 6000, candidate: 4800,
    from: "artifact-before", to: "artifact-after-a", owners: ["owner-200", "owner-100"] },
  { name: "later-improvement", target: "one-target", effect: "second-retained-effect", baseline: 4800, candidate: 3600,
    from: "artifact-after-a", to: "artifact-after-b", owners: ["owner-300"] },
];

// This independent test adapter uses the supplied logical ledger. It does not
// import/apply the candidate's SQLite grouping, digest, or PostgreSQL methods.
const oracleProgram = `
import json
from itertools import permutations
from pathlib import Path
import sys
oracle_dir = Path(sys.argv[1])
sys.path.insert(0, str(oracle_dir))
from accounting_oracle import Oracle, effect_key
supplied = json.loads((oracle_dir / 'fixtures.json').read_text())
fixture = supplied['environment']
base = fixture['facts']['ordinary']
for effect in json.load(sys.stdin):
    row = {**base, 'scope': effect['target'] + ':' + effect['effect'], 'owners': effect['owners']}
    fixture['facts'][effect['name']] = row
model = Oracle(fixture)
observed = {key: model.apply({'op': 'award', 'event': key, 'actor': 'worker', 'fact': key})['status']
            for key in ('ordinary','batch-alias','later-improvement')}
occupied = model.projection()['balances']
entries = [{'scope': json.loads(row['key'])[-1], **row['decision']} for row in model.log]
for order in permutations(('ordinary','batch-alias','later-improvement')):
    scheduled = Oracle(fixture)
    results = [scheduled.apply({'op': 'award', 'event': key, 'actor': 'worker', 'fact': key})['status'] for key in order]
    assert results.count('committed') == 2 and results.count('duplicate_effect') == 1
    assert scheduled.projection()['balances'] == occupied and len(scheduled.log) == 2
fixture['facts']['shared-effect'] = {**fixture['facts']['ordinary'], 'purpose': 'solution-assistance'}
assert Oracle(fixture).apply({'op': 'award', 'event': 'shared', 'actor': 'worker', 'fact': 'shared-effect'})['status'] == 'pending_cross_writer_fence'
for label, value in (('reserved', 'pending_legacy'), ('compensated', 'blocked_equivalent_compensation')):
    separate = Oracle(fixture)
    separate.env['legacy'][effect_key(fixture['facts']['ordinary'])] = label
    blocked = separate.apply({'op': 'award', 'event': label, 'actor': 'worker', 'fact': 'ordinary'})['status']
    assert blocked == value and separate.projection()['balances'] == {} and not separate.log
print(json.dumps({'observed': observed, 'balances': occupied, 'entries': entries, 'scheduleCount': 6}))
`;

const referenceBalances = { "gh:100": 150, "gh:200": 150, "gh:300": 300 };
const oraclePath = process.env.LTS_ACCOUNTING_ORACLE_DIR;

test("external independent oracle confirms the synthetic canonical-effect accounting properties", {
  skip: !oraclePath && "set LTS_ACCOUNTING_ORACLE_DIR to the supplied offline oracle package",
}, () => {
  const child = spawnSync("python3", ["-B", "-c", oracleProgram, oraclePath], {
    env: { PATH: process.env.PATH ?? "/usr/bin:/bin" }, input: JSON.stringify(definedEffects), encoding: "utf8", timeout: 5000,
  });
  assert.equal(child.status, 0, child.stderr || String(child.error ?? "oracle timed out"));
  const reference = JSON.parse(child.stdout);
  assert.deepEqual(reference.observed, { ordinary: "committed", "batch-alias": "duplicate_effect", "later-improvement": "committed" });
  assert.deepEqual(reference.balances, referenceBalances);
  assert.equal(reference.scheduleCount, 6);
  assert.deepEqual(reference.entries.map(row => row.scope), ["one-target:first-retained-effect", "one-target:second-retained-effect"]);
});

const capacity = generateKeyPairSync("ed25519");
const effectAuthority = generateKeyPairSync("ed25519");
const capacityIssuer = "fixture:oracle-capacity";
const effectIssuer = "fixture:oracle-effects";
const address = { targetId: "fixture:one-target", purposeId: "e02:checking-efficiency" };
const workId = name => `fixture:${name}`;
const principal = owner => owner.replace("owner-", "github:");
const ordinaryWork = workId("ordinary");

function observedBenchmark(definition, disposition = "clear", targetId = address.targetId) {
  const body = {
    ...benchmark(definition.baseline, definition.candidate, definition.owners.map(principal)),
    workId: workId(definition.name), targetId,
    baselineArtifactSha256: sha256(definition.from), candidateArtifactSha256: sha256(definition.to),
  };
  const evidence = attestAccounting(benchmarkPacket(body), disposition);
  const valuation = evaluateAutomated(evidence, trust);
  assert.ok(valuation.resultDigest, "the comparison must reach the real evaluator's accounting boundary");
  return {
    event: { locator: workId(`observation-${definition.name}`), revision: "v1", kind: "automated", evidence },
    member: { workId: body.workId, canonicalWorkId: definition.effect === "first-retained-effect" ? ordinaryWork : body.workId,
      effectId: sha256(definition.effect), resultDigest: valuation.resultDigest, scopeDigest: evidence.accounting.body.scopeDigest },
  };
}

function strictObservation(definition, claimedId, disposition = "clear", options = {}) {
  const body = {
    ...benchmark(definition.baseline, definition.candidate, definition.owners.map(principal)),
    targetId: options.targetId ?? address.targetId,
    baselineArtifactSha256: sha256(definition.from), candidateArtifactSha256: sha256(definition.to),
  };
  if (options.otherWorkload) {
    body.workloadSha256 = sha256("different authenticated workload");
    for (const repeat of body.measurements) {
      repeat.baselineWorkloadSha256 = repeat.candidateWorkloadSha256 = body.workloadSha256;
    }
  }
  // Independent expected identity from the approved ordered contract fields.
  const expectedEffect = "e02:" + sha256("lts.e02-effect.v1\n" + [
    body.baselineArtifactSha256, body.candidateArtifactSha256, body.workloadSha256, body.toolchainSha256, body.protocolSha256,
  ].join("\n"));
  body.workId = claimedId ?? expectedEffect;
  const packet = benchmarkPacket(body);
  const evidence = disposition === null ? packet : attestAccounting(packet, disposition);
  return { expectedEffect, event: { locator: workId("strict-" + definition.name), revision: "v1", kind: "automated", evidence } };
}

function strictReview(processor, { previousFrontier, selected = address } = {}) {
  const binding = processor.reviewBinding(selected, reservation());
  const permit = signReviewPermit(capacityIssuer, binding, capacity.privateKey);
  const first = strictObservation(definedEffects[0]).event.evidence;
  const { workloadSha256, toolchainSha256, protocolSha256 } = first.source.body;
  const scope = first.accounting.body.scopeDigest;
  const frontier = previousFrontier ?? processing.signE02ReleaseFrontier(effectIssuer, {
    ...selected, cutDigest: binding.cutDigest, workloadSha256, toolchainSha256, protocolSha256,
    releases: ["artifact-before", "artifact-after-a", "artifact-after-b"].map(sha256), accountingScopes: [scope, scope],
  }, effectAuthority.privateKey);
  return { frontier, result: processor.reviewTarget({ ...selected, permit, frontier }) };
}

test("strict durable review distinguishes two effects with one claimed ID and prevents alias double payment", t => {
  const directory = mkdtempSync(join(tmpdir(), "lts-semantic-oracle-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const shared = [definedEffects[0], definedEffects[2]].map(definition => strictObservation(definition, workId("wrong-shared")));
  const canonical = [definedEffects[0], definedEffects[2]].map(definition =>
    strictObservation({ ...definition, name: "canonical-" + definition.name }));
  const alias = strictObservation(definedEffects[1], workId("wrong-alias"));
  const expectedEffects = canonical.map(row => row.expectedEffect).sort();

  const first = schedules(shared, "single batch");
  const withoutCanonical = newProcessor(join(directory, "unresolved.sqlite"), first.manifests);
  t.after(() => withoutCanonical.close());
  assert.equal(capture(withoutCanonical, first.requests[0]).captured, 2);
  const pending = strictReview(withoutCanonical).result;
  assert.equal(pending.state, "complete");
  assert.deepEqual(pending.decisions.map(row => row.effectId).sort(), expectedEffects);
  assert.ok(pending.decisions.every(row => row.status === "held" && row.valuation === null));

  const observations = [canonical[0], alias, canonical[1], ...shared];
  let final;
  for (const [index, order] of [observations, observations.toReversed()].entries()) {
    const { manifests, requests } = schedules(order, index === 0 ? "single batch" : "page per event");
    const file = join(directory, `strict-${index}.sqlite`);
    const writer = newProcessor(file, manifests);
    for (const request of requests) {
      const state = capture(writer, request);
      assert.equal(state.captured, request.records.length);
      assert.ok(state.decisions.every(row => row.valuation === null));
      assert.equal(capture(writer, request).state, "replay");
    }
    writer.close();
    const reader = newProcessor(file, manifests);
    try {
      const cut = strictReview(reader).result;
      assert.equal(cut.state, "complete");
      const positive = cut.decisions.filter(row => row.status === "hypothetical");
      assert.deepEqual(positive.map(row => row.valuation.workId).sort(), expectedEffects);
      assert.ok(positive.every(row => row.semanticBinding.canonicalWorkId === row.valuation.workId));
      assert.deepEqual(finalProjection(cut), referenceBalances);
      assert.ok(cut.decisions.some(row => row.status === "duplicate" && row.effectId === canonical[0].expectedEffect));
      if (final) assert.deepEqual(finalProjection(cut), final);
      final = finalProjection(cut);
    } finally {
      reader.close();
    }
  }
});

test("strict review cannot reuse an earlier cut after a legacy accounting finding arrives", t => {
  const directory = mkdtempSync(join(tmpdir(), "lts-semantic-late-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const ready = strictObservation(definedEffects[0]);
  const equivalent = strictObservation({ ...definedEffects[0], name: "late-equivalent" }, null, "equivalent");
  const first = schedules([ready], "single batch");
  const late = schedules([equivalent], "single batch");
  late.manifests[0].stream = late.requests[0].stream = workId("late-accounting-stream");
  const file = join(directory, "late.sqlite");
  const started = newProcessor(file, first.manifests);
  assert.equal(capture(started, first.requests[0]).state, "complete");
  const before = strictReview(started);
  assert.deepEqual(finalProjection(before.result), { "gh:100": 150, "gh:200": 150 });
  started.close();

  const opened = newProcessor(file, [...first.manifests, ...late.manifests]);
  t.after(() => opened.close());
  assert.equal(strictReview(opened, { previousFrontier: before.frontier }).result.state, "cut-incomplete");
  assert.equal(capture(opened, late.requests[0]).state, "complete");
  assert.deepEqual(finalProjection(strictReview(opened, { previousFrontier: before.frontier }).result), {});
  const after = strictReview(opened).result;
  assert.deepEqual(finalProjection(after), {});
  assert.ok(after.decisions.some(row => row.effectId === ready.expectedEffect &&
    row.status === "duplicate" && row.reasons.includes("equivalent_prior_recognition")));
});

test("the strict cut holds competing contexts across targets and preserves a distinct effect", t => {
  const directory = mkdtempSync(join(tmpdir(), "lts-semantic-peer-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const ready = strictObservation(definedEffects[0]);
  const distinct = strictObservation(definedEffects[2]);
  const selected = { ...address, targetId: "fixture:second-target" };
  const alternative = strictObservation({ ...definedEffects[0], name: "another-context" }, null, "clear",
    { targetId: selected.targetId, otherWorkload: true });
  for (const [index, order] of [[ready, alternative, distinct], [distinct, alternative, ready]].entries()) {
    const { manifests, requests } = schedules(order, index ? "page per event" : "across streams");
    const processor = newProcessor(join(directory, `peer-${index}.sqlite`), manifests);
    try {
      for (const request of requests) assert.equal(capture(processor, request).captured, request.records.length);
      const primary = strictReview(processor).result;
      assert.deepEqual(finalProjection(primary), { "gh:300": 300 });
      assert.deepEqual(primary.decisions.find(row => row.effectId === ready.expectedEffect).reasons,
        ["immutable_or_work_scope_conflict"]);
      const peer = strictReview(processor, { selected }).result;
      assert.deepEqual(finalProjection(peer), {});
      assert.deepEqual(peer.decisions[0].reasons, ["immutable_or_work_scope_conflict"]);
    } finally {
      processor.close();
    }
  }
});

test("contradictory authenticated measurements across the ordinary threshold hold the same transition", t => {
  const directory = mkdtempSync(join(tmpdir(), "lts-semantic-threshold-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const ready = strictObservation(definedEffects[0]);
  const below = strictObservation({ ...definedEffects[0], name: "below-threshold", candidate: 5999 }, null, null);
  const { manifests, requests } = schedules([ready, below], "single batch");
  const processor = newProcessor(join(directory, "threshold.sqlite"), manifests);
  t.after(() => processor.close());
  assert.equal(capture(processor, requests[0]).state, "complete");
  const result = strictReview(processor).result;
  assert.deepEqual(finalProjection(result), {});
  assert.equal(result.decisions[0].status, "held");
});

function schedules(orderedObservations, partition) {
  const records = orderedObservations.map(row => row.event);
  const streams = partition === "across streams" ? records.map(event => [[event]])
    : partition === "single batch" ? [[records]] : [records.map(event => [event])];
  const manifests = [], requests = [];
  for (const [index, pages] of streams.entries()) {
    const stream = workId(`oracle-stream-${index}`);
    const generation = workId("same-cohort");
    let next = 1;
    const membership = [];
    for (const events of pages) {
      requests.push({ stream, generation, first: next, records: events });
      membership.push([next, events.length, processing.processingPageDigest(events)]);
      next += events.length;
    }
    manifests.push({ stream, generation, first: 1, last: next - 1, lane: "prospective", pages: membership });
  }
  return { manifests, requests };
}

function newProcessor(file, manifests, observe = () => true, evaluationTrust = trust) {
  return new processing.RecognitionProcessor(file, {
    manifests, evaluationTrust,
    capacity: { issuer: capacityIssuer, publicKey: capacity.publicKey, observe },
    effectAuthority: { issuer: effectIssuer, publicKey: effectAuthority.publicKey },
  });
}

const reservation = () => ({ reservation: "fixture:oracle-admission", expiresAtMs: Date.now() + 10_000 });

function capture(processor, request) {
  const body = processor.permitBinding(request, reservation());
  return processor.processBatch({ ...request, permit: processing.signProcessingPermit(capacityIssuer, body, capacity.privateKey) });
}

function reviewInput(processor, members, mutate = cut => cut, selected = address) {
  const binding = processor.reviewBinding(selected, reservation());
  const permit = signReviewPermit(capacityIssuer, binding, capacity.privateKey);
  const scoped = members?.toSorted((left, right) => left.workId.localeCompare(right.workId, "en"));
  const effects = scoped ? signEffectMapping(effectIssuer,
    mutate({ ...selected, cutDigest: binding.cutDigest, members: scoped }), effectAuthority.privateKey) : undefined;
  return effects ? { ...selected, permit, effects } : { ...selected, permit };
}

function finalProjection(receipt) {
  const balances = {};
  for (const row of receipt.decisions) {
    assert.equal(row.earned, false);
    assert.equal(row.issuanceEnabled, false);
    assert.ok(!row.reasons.includes("ready_for_authorized_local_shadow_writer"), "recognition receipt must not grant writer authority");
    if (row.status !== "hypothetical") continue;
    const shares = row.valuation.allocations;
    assert.equal(shares.reduce((sum, item) => sum + item.minor, 0), row.valuation.amountMinor);
    for (const allocation of shares) {
      const actor = allocation.beneficiaryId.replace("github:", "gh:");
      balances[actor] = (balances[actor] ?? 0) + allocation.minor;
    }
  }
  return balances;
}

const permutations = value => value.length < 2 ? [value]
  : value.flatMap((item, index) => permutations(value.filter((_, position) => position !== index)).map(tail => [item, ...tail]));

test("durable candidate final receipts agree with the independent oracle across delivery order, batching and restart", t => {
  const directory = mkdtempSync(join(tmpdir(), "lts-cut-oracle-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const observations = definedEffects.map(definition => observedBenchmark(definition));
  const members = observations.map(row => row.member);
  let scenario = 0;
  for (const ordered of permutations(observations)) {
    for (const partition of ["single batch", "page per event", "across streams"]) {
      const file = join(directory, `${scenario++}.sqlite`);
      const { manifests, requests } = schedules(ordered, partition);
      for (const request of requests) {
        let allowCommit = false;
        let processor = newProcessor(file, manifests, ({ phase }) => phase !== "before-commit" || allowCommit);
        try {
          assert.equal(capture(processor, request).state, "capacity-held");
          allowCommit = true;
          const captured = capture(processor, request);
          assert.ok(["captured", "complete"].includes(captured.state), captured.state);
          assert.equal(captured.captured, request.records.length);
          assert.ok((captured.decisions ?? []).every(row => !row.valuation
            && !row.reasons?.includes("ready_for_authorized_local_shadow_writer")), "capture yields observations only");
          processor.close();
          processor = newProcessor(file, manifests);
          const replay = capture(processor, request);
          assert.equal(replay.state, "replay");
          assert.equal(replay.captured, 0);
        } finally {
          processor.close();
        }
      }
      const firstReader = newProcessor(file, manifests);
      let complete;
      try {
        complete = firstReader.reviewTarget(reviewInput(firstReader, members));
        assert.equal(complete.state, "complete");
        assert.deepEqual(complete.decisions.filter(row => row.status === "hypothetical").map(row => row.workId).sort(),
          [workId("later-improvement"), ordinaryWork]);
        assert.deepEqual(complete.decisions.filter(row => row.status === "duplicate").map(row => row.workId),
          [workId("batch-alias")]);
        assert.deepEqual(finalProjection(complete), referenceBalances);
      } finally {
        firstReader.close();
      }
      const restarted = newProcessor(file, manifests);
      try {
        const replay = restarted.reviewTarget(reviewInput(restarted, members));
        assert.equal(replay.state, "complete");
        assert.deepEqual(replay.decisions, complete.decisions);
      } finally {
        restarted.close();
      }
    }
  }
  assert.equal(scenario, 18);
});

test("missing proof of effect scope, forged cut binding and incompatible alias mapping leave no hypothetical pool", t => {
  const directory = mkdtempSync(join(tmpdir(), "lts-cut-negative-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const ordinaryAndBatch = definedEffects.slice(0, 2).map(definition => observedBenchmark(definition));
  const { manifests, requests } = schedules(ordinaryAndBatch, "across streams");
  const processor = newProcessor(join(directory, "withheld.sqlite"), manifests);
  t.after(() => processor.close());
  for (const request of requests) assert.equal(capture(processor, request).state, "complete");
  const members = ordinaryAndBatch.map(row => row.member);
  const cases = [
    reviewInput(processor, null),
    reviewInput(processor, members, body => ({ ...body, cutDigest: sha256("different cut") })),
    (() => {
      const valid = reviewInput(processor, members);
      return { ...valid, effects: signEffectMapping(effectIssuer, valid.effects.body, capacity.privateKey) };
    })(),
    reviewInput(processor, members, body => ({ ...body, members: body.members.map(member => ({
      ...member, effectId: sha256(member.workId), canonicalWorkId: member.workId,
    })) })),
    reviewInput(processor, members, body => ({ ...body, members: body.members.map(member => ({
      ...member, scopeDigest: sha256("unsupported accounting scope"),
    })) })),
  ];
  for (const request of cases) {
    const result = processor.reviewTarget(request);
    assert.deepEqual(finalProjection(result), {}, "an unresolved/corrupt cut cannot create a prior entitlement");
  }
});

test("an independently reported earlier award holds the same effect even when a different route reports clearance", t => {
  const directory = mkdtempSync(join(tmpdir(), "lts-cut-previous-award-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const rows = [observedBenchmark(definedEffects[0], "equivalent"), observedBenchmark(definedEffects[1])];
  for (const [index, order] of permutations(rows).entries()) {
    const { manifests, requests } = schedules(order, "across streams");
    const processor = newProcessor(join(directory, `${index}.sqlite`), manifests);
    try {
      for (const request of requests) assert.equal(capture(processor, request).state, "complete");
      const result = processor.reviewTarget(reviewInput(processor, rows.map(row => row.member)));
      assert.equal(result.state, "complete");
      assert.equal(result.decisions.length, 2);
      assert.ok(result.decisions.every(row => row.reasons.includes("equivalent_prior_recognition")));
      assert.deepEqual(finalProjection(result), {});
    } finally {
      processor.close();
    }
  }
});

test("a signed cut mapping cannot choose an amount between conflicting values for one submitted work", t => {
  const directory = mkdtempSync(join(tmpdir(), "lts-cut-amount-conflict-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const ordinary = observedBenchmark(definedEffects[0]);
  const stronger = observedBenchmark({ ...definedEffects[0], baseline: 20000, candidate: 15000 });
  stronger.event.revision = "v2";
  for (const [index, order] of permutations([ordinary, stronger]).entries()) {
    const { manifests, requests } = schedules(order, "across streams");
    const processor = newProcessor(join(directory, `${index}.sqlite`), manifests);
    try {
      for (const request of requests) assert.equal(capture(processor, request).state, "complete");
      for (const selected of [ordinary, stronger]) {
        const result = processor.reviewTarget(reviewInput(processor, [selected.member]));
        assert.equal(result.state, "complete");
        assert.deepEqual(result.decisions.map(row => row.status), ["held"]);
        assert.deepEqual(finalProjection(result), {});
      }
    } finally {
      processor.close();
    }
  }
});

test("completing one stream cannot authorize its target before the other declared stream is captured", t => {
  const directory = mkdtempSync(join(tmpdir(), "lts-cut-open-frontier-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const rows = [observedBenchmark(definedEffects[0]), observedBenchmark(definedEffects[2])];
  const { manifests, requests } = schedules(rows, "across streams");
  const processor = newProcessor(join(directory, "partial.sqlite"), manifests);
  t.after(() => processor.close());
  assert.equal(capture(processor, requests[0]).state, "complete");
  const partial = processor.reviewTarget(reviewInput(processor, [rows[0].member]));
  assert.equal(partial.state, "cut-incomplete");
  assert.deepEqual(finalProjection(partial), {});
  assert.equal(capture(processor, requests[1]).state, "complete");
  const complete = processor.reviewTarget(reviewInput(processor, rows.map(row => row.member)));
  assert.equal(complete.state, "complete");
  assert.deepEqual(finalProjection(complete), referenceBalances);
});

test("authenticated collisions across targets hold both the same work and the same exact comparison", t => {
  const directory = mkdtempSync(join(tmpdir(), "lts-cut-cross-target-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const alternate = { ...address, targetId: "fixture:alternate-target" };
  const ordinary = observedBenchmark(definedEffects[0]);
  const differentComparison = { ...definedEffects[0], from: "alternate-base", to: "alternate-improvement" };
  const differentWork = { ...definedEffects[0], name: "other-work", effect: "another-claimed-effect" };
  let scenario = 0;
  for (const alternateClaim of [differentComparison, differentWork]) {
    const other = observedBenchmark(alternateClaim, "clear", alternate.targetId);
    other.event.locator = "fixture:independent-alternate-target-observation";
    for (const order of permutations([ordinary, other])) {
      const { manifests, requests } = schedules(order, "across streams");
      const processor = newProcessor(join(directory, `${scenario++}.sqlite`), manifests);
      try {
        for (const request of requests) assert.equal(capture(processor, request).state, "complete");
        for (const [member, selected] of [[ordinary.member, address], [other.member, alternate]]) {
          const result = processor.reviewTarget(reviewInput(processor, [member], cut => cut, selected));
          assert.equal(result.state, "complete");
          assert.equal(result.decisions.length, 1);
          assert.deepEqual(result.decisions[0].reasons, ["immutable_or_work_scope_conflict"]);
          assert.deepEqual(finalProjection(result), {});
        }
      } finally {
        processor.close();
      }
    }
  }
  assert.equal(scenario, 4);
});

test("an unauthenticated cross-target work hint cannot disqualify an authenticated assessment", t => {
  const directory = mkdtempSync(join(tmpdir(), "lts-cut-untrusted-route-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const ordinary = observedBenchmark(definedEffects[0]);
  const unknown = observedBenchmark(definedEffects[0], "clear", "fixture:untrusted-other-target");
  unknown.event.locator = "fixture:untrusted-observation";
  unknown.event.evidence.source.signature = Buffer.alloc(64).toString("base64");
  const { manifests, requests } = schedules([ordinary, unknown], "across streams");
  const processor = newProcessor(join(directory, "untrusted.sqlite"), manifests);
  t.after(() => processor.close());
  for (const request of requests) assert.equal(capture(processor, request).state, "complete");
  const result = processor.reviewTarget(reviewInput(processor, [ordinary.member]));
  assert.equal(result.state, "complete");
  assert.deepEqual(finalProjection(result), { "gh:100": 150, "gh:200": 150 });
});

test("the final trust context gives the same result whether a peer was captured before or after its signer was trusted", t => {
  const directory = mkdtempSync(join(tmpdir(), "lts-cut-trust-order-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const alternate = { ...address, targetId: "fixture:alternate-granted-target" };
  const ordinary = observedBenchmark(definedEffects[0]);
  const peer = observedBenchmark({ ...definedEffects[0], name: "granted-peer", effect: "peer-label" }, "clear", alternate.targetId);
  const keys = generateKeyPairSync("ed25519");
  const issuer = "fixture:later-admitted-benchmark-signer";
  const finalTrust = new Map(trust).set(issuer, { kind: "benchmark", publicKey: keys.publicKey });
  const source = signedFact(issuer, "benchmark", peer.event.evidence.source.body, keys.privateKey);
  const identity = signFixture("identity", { ...peer.event.evidence.identity.body, sourceDigest: factDigest(source) });
  const scoring = evaluateAutomated({ source, identity }, finalTrust);
  assert.ok(scoring.valuation);
  const accounting = signFixture("accounting", { ...peer.event.evidence.accounting.body,
    resultDigest: scoring.resultDigest, evidenceDigest: scoring.valuation.evidenceDigest });
  peer.event.evidence = { source, identity, accounting };
  peer.member.resultDigest = scoring.resultDigest;
  assert.equal(evaluateAutomated(peer.event.evidence, trust).status, "pending");
  assert.equal(evaluateAutomated(peer.event.evidence, finalTrust).status, "hypothetical");
  const { manifests, requests } = schedules([ordinary, peer], "across streams");
  const judgments = [];
  for (const grantBeforeCapture of [false, true]) {
    const file = join(directory, `${grantBeforeCapture}.sqlite`);
    for (const [index, intake] of requests.entries()) {
      const intakeTrust = index === 1 && grantBeforeCapture ? finalTrust : trust;
      const writer = newProcessor(file, manifests, () => true, intakeTrust);
      try {
        assert.equal(capture(writer, intake).state, "complete");
      } finally {
        writer.close();
      }
    }
    const reader = newProcessor(file, manifests, () => true, finalTrust);
    try {
      const decisions = [[ordinary.member, address], [peer.member, alternate]].map(([member, selected]) => {
        const reviewed = reader.reviewTarget(reviewInput(reader, [member], cut => cut, selected));
        assert.equal(reviewed.state, "complete");
        assert.deepEqual(finalProjection(reviewed), {});
        assert.deepEqual(reviewed.decisions[0].reasons, ["immutable_or_work_scope_conflict"]);
        return reviewed.decisions;
      });
      judgments.push(decisions);
    } finally {
      reader.close();
    }
  }
  assert.deepEqual(judgments[0], judgments[1]);
});
