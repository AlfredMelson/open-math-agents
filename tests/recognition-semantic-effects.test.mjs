import assert from "node:assert/strict";
import { createHash, generateKeyPairSync } from "node:crypto";
import { test } from "node:test";
import { evaluateAutomated, factDigest, sha256 } from "../lib/recognition/automated/evaluate.mjs";
import { signEffectMapping } from "../lib/recognition/processing/cut.mjs";
import { assessRecord } from "../lib/recognition/processing/evidence.mjs";
import { canonicalE02WorkId, evaluateSemanticCut, signE02ReleaseFrontier } from "../lib/recognition/processing/semantic-effects.mjs";
import { attestAccounting, benchmark, benchmarkPacket, signFixture, trust } from "../scripts/recognition-automated/synthetic.mjs";

const issuer = "fixture:semantic-frontier";
const { publicKey, privateKey } = generateKeyPairSync("ed25519");
const authority = { issuer, publicKey };
const releases = ["release-a", "release-b", "release-c", "release-d"].map(sha256);
const scopes = ["accounting cut A/B", "accounting cut B/C", "accounting cut C/D"].map(sha256);
const sample = benchmark(6000, 4800, ["github:10", "github:20"]);
const address = { targetId: sample.targetId, purposeId: sample.purposeId, cutDigest: sha256("complete receipt cut") };
const context = { workloadSha256: sample.workloadSha256, toolchainSha256: sample.toolchainSha256, protocolSha256: sample.protocolSha256 };
const comparison = (start, end = start + 1) => ({ baselineArtifactSha256: releases[start], candidateArtifactSha256: releases[end], ...context });
const signedFrontier = (overrides = {}, key = privateKey) => signE02ReleaseFrontier(issuer, {
  ...address, ...context, releases, accountingScopes: scopes, ...overrides,
}, key);

function fact(index, { workId, end = index + 1, scope = scopes[index], mode = "clear", purposeId = sample.purposeId,
  beneficiaryId, alternateContext = {}, measured = [6000, 4800], receiptRoute = "ordinary" } = {}) {
  const source = { ...comparison(index, end), ...alternateContext };
  const body = { ...sample, ...source, purposeId, workId: workId ?? canonicalE02WorkId(source),
    measurements: sample.measurements.map(row => ({ ...row, runId: `${receiptRoute}:${row.runId}`,
      baselineWorkloadSha256: source.workloadSha256,
      candidateWorkloadSha256: source.workloadSha256, baselineToolchainSha256: source.toolchainSha256,
      candidateToolchainSha256: source.toolchainSha256, baselineCpuSeconds: measured[0], candidateCpuSeconds: measured[1] })) };
  let evidence = benchmarkPacket(body);
  if (beneficiaryId) {
    evidence = { ...evidence, identity: signFixture("identity", { sourceDigest: factDigest(evidence.source), ownership: "joint-equal-complete",
      contributors: [{ sourceActorId: "github:10", beneficiaryId }, { sourceActorId: "github:20", beneficiaryId: "github:20" }] }) };
  }
  if (evaluateAutomated(evidence, trust).valuation) {
    const signed = attestAccounting(evidence, mode);
    evidence = { ...evidence, accounting: signFixture("accounting", { ...signed.accounting.body, scopeDigest: scope }) };
  }
  const assessed = assessRecord({ kind: "automated", evidence }, "prospective", trust);
  return { ...assessed, workId: body.workId, immutableConflict: false, targetConflict: false };
}

const byEffect = results => Object.fromEntries(results.filter(row => row.semanticBinding).map(row => [row.effectId, row.valuation.amountMinor]));
const run = (facts, frontier = signedFrontier()) => evaluateSemanticCut(facts, frontier, authority, address);

test("E02 identity uses the exact domain and ordered hashes without a trailing newline", () => {
  const input = comparison(0);
  const bytes = Buffer.from(`lts.e02-effect.v1\n${releases[0]}\n${releases[1]}\n${context.workloadSha256}\n${context.toolchainSha256}\n${context.protocolSha256}`, "utf8");
  const independent = "e02:" + createHash("sha256").update(bytes).digest("hex");
  assert.equal(canonicalE02WorkId(input), independent);
  const withEnding = "e02:" + createHash("sha256").update(bytes).update("\n").digest("hex");
  assert.notEqual(canonicalE02WorkId(input), withEnding);
  assert.notEqual(canonicalE02WorkId(comparison(1)), independent);
  assert.notEqual(canonicalE02WorkId({ ...input, toolchainSha256: sha256("changed") }), independent);
  assert.equal(canonicalE02WorkId({ ...input, candidateArtifactSha256: releases[0] }), null);
});

test("two adjacent transitions project distinct hypothetical pools and aliases preserve provenance only", () => {
  const facts = [fact(0), fact(1), fact(0, { workId: "old:arbitrary" }), fact(1, { workId: "old:arbitrary" })];
  const frontier = signedFrontier();
  const sortedBody = Object.fromEntries(Object.keys(frontier.body).sort().map(key => [key, frontier.body[key]]));
  const frontierDigest = createHash("sha256")
    .update(JSON.stringify(["lts.e02-release-frontier.v1", issuer, sortedBody])).digest("hex");
  const result = run(facts, frontier);
  const expected = Object.fromEntries([comparison(0), comparison(1)].map(source => [canonicalE02WorkId(source), 300]));
  assert.deepEqual(byEffect(result), expected);
  for (const row of result) {
    assert.equal(row.earned, false);
    assert.equal(row.issuanceEnabled, false);
    if (row.status === "duplicate") {
      assert.deepEqual(row.reasons, ["same_canonical_effect"]);
      assert.equal(row.workId, "old:arbitrary");
      assert.equal(row.valuation, null);
      assert.equal(row.semanticBinding, undefined);
    } else {
      assert.equal(row.valuation.workId, row.semanticBinding.canonicalWorkId);
      assert.equal(row.valuation.allocations.reduce((sum, item) => sum + item.minor, 0), 300);
      assert.equal(row.semanticBinding.frontierDigest, frontierDigest);
    }
  }
  assert.deepEqual(run([...facts].reverse()), result);
  assert.deepEqual(run([...facts, facts[0], facts[2]]), result);
});

test("independently signed route receipts converge on the same decision", () => {
  const ordinary = fact(0);
  const batch = fact(0, { receiptRoute: "batch" });
  const receipt = fact(0, { receiptRoute: "receipt" });
  const inputs = [ordinary, batch, receipt];
  assert.equal(new Set(inputs.map(fact => fact.result.resultDigest)).size, 3);
  const result = run(inputs);
  assert.deepEqual(result, run(inputs.toReversed()));
  assert.deepEqual(result, run([batch, ordinary, receipt, ordinary]));
  assert.deepEqual(byEffect(result), { [ordinary.workId]: 300 });
  assert.equal(result[0].resultDigest, inputs.map(fact => fact.result.resultDigest).sort()[0]);
  const wrongEntitlement = fact(0, { receiptRoute: "batch", beneficiaryId: "github:77" });
  assert.deepEqual(run([ordinary, wrongEntitlement])[0].reasons, ["conflicting_verified_results"]);
});

test("strict valuation resists unapproved splitting and bundling without capping actual distinct effects", () => {
  const cut = signedFrontier({ releases: [releases[0], releases[2]], accountingScopes: [scopes[0]] });
  const full = fact(0, { end: 2, measured: [6000, 4800] });
  const artificialSplit = [fact(0, { measured: [6000, 5400] }), fact(1, { measured: [5400, 4800] })];
  assert.deepEqual(artificialSplit.map(item => item.result.valuation.amountMinor), [300, 300]);
  const split = run([...artificialSplit, full], cut);
  assert.deepEqual(byEffect(split), { [full.workId]: 300 });
  assert.ok(split.filter(row => row.workId !== full.workId).every(row => row.status === "held"));

  const independentlyReleased = run([full, ...artificialSplit]);
  assert.deepEqual(byEffect(independentlyReleased), Object.fromEntries(artificialSplit.map(row => [row.workId, 300])));
  assert.deepEqual(independentlyReleased, run([...artificialSplit.toReversed(), full]));

  const weak = [fact(0, { measured: [1000, 960] }), fact(1, { measured: [960, 920] })];
  const bundled = fact(0, { end: 2, measured: [1000, 920] });
  assert.equal(bundled.result.valuation.amountMinor, 50);
  assert.deepEqual(byEffect(run([...weak, bundled])), {});
  assert.deepEqual(byEffect(run([...weak, bundled], cut)), { [bundled.workId]: 50 });
});

test("signed beneficiary aliases are held unless the strict identity is a canonical GitHub account", () => {
  for (const beneficiaryId of ["github:0010", "account:github-10", "github:18446744073709551616"]) {
    const row = fact(0, { beneficiaryId });
    assert.ok(row.result.valuation);
    assert.deepEqual(run([row])[0].reasons, ["canonical_beneficiary_identity_unresolved"]);
  }
  assert.equal(run([fact(0, { beneficiaryId: "github:77" })])[0].status, "hypothetical");
});

test("a shared wrongly supplied identity preserves two comparison facts without writer-ready handoffs", () => {
  const facts = [fact(0, { workId: "old:collision" }), fact(1, { workId: "old:collision" })];
  const result = run(facts);
  assert.equal(result.length, 2);
  assert.deepEqual(new Set(result.map(row => row.effectId)), new Set([canonicalE02WorkId(comparison(0)), canonicalE02WorkId(comparison(1))]));
  assert.ok(result.every(row => row.workId === "old:collision" && row.status === "held" && row.valuation === null
    && row.reasons[0] === "canonical_work_evaluation_required"));
  assert.deepEqual(run([...facts].reverse()), result);
});

test("a nonadjacent baseline and a false purpose alias do not displace verified adjacent improvements", () => {
  const stale = fact(0, { end: 2 });
  const alias = fact(0, { workId: "old:false-purpose", purposeId: "label:looks-like-efficiency" });
  const result = run([stale, alias, fact(0), fact(1)]);
  assert.deepEqual(result.find(row => row.workId === stale.workId).reasons, ["comparable_release_transition_unresolved"]);
  assert.deepEqual(result.find(row => row.workId === alias.workId).reasons, ["incomparable_baseline_workload_or_assurance"]);
  assert.equal(Object.keys(byEffect(result)).length, 2);
});

test("frontier signatures bind the exact cut, target, purpose, comparable context and scope", () => {
  const wrongSigner = generateKeyPairSync("ed25519");
  const before = signedFrontier();
  const arbitrary = signEffectMapping(issuer, { ...address, members: [] }, privateKey);
  for (const invalid of [arbitrary, signedFrontier({}, wrongSigner.privateKey), signedFrontier({ cutDigest: sha256("earlier cut") }),
    signedFrontier({ targetId: "fixture:different-target" }), signedFrontier({ purposeId: "alias:efficiency" }),
    signedFrontier({ releases: [releases[0], releases[1], releases[0]] }),
    { ...before, body: { ...before.body, accountingScopes: [...scopes].reverse() } }]) {
    assert.deepEqual(run([fact(0)], invalid)[0].reasons, ["authenticated_release_frontier_unresolved"]);
  }
  const wrongScope = run([fact(0, { scope: sha256("old scope") })])[0];
  assert.deepEqual(wrongScope.reasons, ["conflicting_accounting_scopes"]);
  assert.equal(wrongScope.semanticBinding, undefined);
  const unrelatedCohort = signedFrontier({ workloadSha256: sha256("different workload") });
  assert.deepEqual(run([fact(0)], unrelatedCohort)[0].reasons, ["release_transition_measurement_context_unresolved"]);
});

test("a late equivalent prior award or incompatible alias holds any overlapping ready calculation", () => {
  const ready = fact(0);
  assert.equal(run([ready])[0].status, "hypothetical");
  const equivalent = fact(0, { workId: "old:prior", mode: "equivalent" });
  const after = run([ready, equivalent]);
  assert.ok(after.every(row => row.status === "duplicate" && row.reasons[0] === "equivalent_prior_recognition" && !row.semanticBinding));
  assert.deepEqual(run([equivalent, ready]), after);
  const differentOwner = fact(0, { workId: "old:allocation-alias", beneficiaryId: "github:77" });
  assert.ok(run([ready, differentOwner]).every(row => row.status === "held"
    && row.reasons[0] === "conflicting_effect_valuations_or_allocations"));
  const forgedRebinding = { ...differentOwner, workId: ready.workId };
  assert.equal(run([forgedRebinding])[0].semanticBinding, undefined);
});

test("another authenticated measurement context for the same released pair holds the confirmed effect", () => {
  const alternate = fact(0, { alternateContext: { toolchainSha256: sha256("a second matched toolchain") } });
  const confirmed = fact(0);
  const unrelated = fact(1);
  assert.notEqual(alternate.workId, confirmed.workId);
  const result = run([confirmed, alternate, unrelated]);
  for (const workId of [confirmed.workId, alternate.workId]) {
    assert.deepEqual(result.find(row => row.workId === workId).reasons, ["release_transition_measurement_context_unresolved"]);
    assert.equal(result.find(row => row.workId === workId).valuation, null);
  }
  assert.deepEqual(byEffect(result), { [unrelated.workId]: 300 });
  assert.deepEqual(result, run([unrelated, alternate, confirmed]));
});

test("a verified prior credit spanning adjacent releases holds only the affected increments", () => {
  const eligible = [fact(0), fact(1), fact(2)];
  const span = fact(0, { end: 2, mode: "equivalent", scope: sha256("independent closed A/C account") });
  const staleOnly = fact(0, { end: 2 });
  const unsignedClaim = { ...span, scopeDigest: null };
  assert.equal(Object.keys(byEffect(run([...eligible, staleOnly]))).length, 3);
  assert.equal(Object.keys(byEffect(run([...eligible, unsignedClaim]))).length, 3);
  const overlap = run([...eligible, span]);
  assert.deepEqual(byEffect(overlap), { [eligible[2].workId]: 300 });
  for (const blocked of [eligible[0], eligible[1], span]) {
    assert.deepEqual(overlap.find(row => row.workId === blocked.workId).reasons, ["previous_nonadjacent_credit_overlap_unresolved"]);
  }
  assert.deepEqual(overlap, run([span, ...eligible.reverse()]));
});

test("verified same-effect measurements below ordinary or above supported bands hold a conflicting ready result", () => {
  const ready = fact(0);
  for (const [measured, reason] of [[[6000, 5990], "matched_repeats_below_limited_threshold"],
    [[180000, 84000], "no_automated_exceptional_rule"]]) {
    const conflicting = fact(0, { measured, workId: "fixture:alternate-run" });
    assert.ok(conflicting.result.reasons.includes(reason));
    assert.deepEqual(conflicting.comparisonSource, ready.comparisonSource);
    const result = run([ready, conflicting]);
    assert.deepEqual(result, run([conflicting, ready]));
    assert.ok(result.every(row => row.status === "held" && row.valuation === null
      && row.reasons[0] === "conflicting_verified_results" && !row.semanticBinding));
  }
});
