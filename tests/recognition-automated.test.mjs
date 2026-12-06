import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { evaluateAutomated, policyBinding, sha256 } from "../lib/recognition/automated/evaluate.mjs";
import { attestAccounting, benchmark, benchmarkPacket, signFixture, trust } from "../scripts/recognition-automated/synthetic.mjs";

const assess = packet => evaluateAutomated(packet, trust);
const qualified = (baseline, candidate, contributors) => benchmarkPacket(benchmark(baseline, candidate, contributors));
const target = (packet, reason) => {
  const result = assess(packet);
  assert.ok(result.reasons.includes(reason), JSON.stringify(result));
  assert.equal(result.earned, false);
  return result;
};

test("the sealed policy retains the candidate schedule and matrix", () => {
  const read = name => readFileSync(new URL(`../lib/recognition/automated/${name}`, import.meta.url));
  const policy = JSON.parse(read("policy.json"));
  const matrix = JSON.parse(read("category-matrix.json"));
  const previous = JSON.parse(readFileSync(new URL("../lib/recognition/policy/candidate-v1.2.json", import.meta.url)));
  assert.equal(policyBinding.policyDigest, sha256(read("policy.json")));
  assert.equal(policy.categoryMatrixSha256, sha256(read("category-matrix.json")));
  assert.equal(policy.rules.checkingEfficiency.protocolSha256, sha256(read("e02-protocol.json")));
  assert.deepEqual(policy.bands, Object.fromEntries(Object.entries(previous.bands).map(([id, band]) => [id, band.minor])));
  assert.equal(policy.exceptionalPolicyMaximumMinor, null);
  assert.equal(policy.issuanceEnabled, false);
  assert.equal(matrix.rows.length, 52);
  assert.deepEqual(matrix.rows.map(row => row.id), Object.keys(previous.categories));
  for (const row of matrix.rows) {
    const original = previous.categories[row.id];
    assert.equal(row.name, original.proposal_work_type);
    assert.equal(row.route, original.route);
    assert.deepEqual(row.scopes, original.scopes);
    assert.deepEqual(row.referenceEvidenceRoles, original.minimum_evidence_roles);
    assert.deepEqual(row.referenceActivationGates, original.activation_gates);
    for (const field of ["machineEvidence", "eligibility", "valuation", "allocation", "blocker"]) {
      assert.equal(typeof row[field], "string");
      assert.ok(row[field].length, `${row.id} ${field}`);
    }
  }
  assert.deepEqual(matrix.rows.filter(row => row.status === "deterministic_local").map(row => row.id), ["E02"]);
  assert.deepEqual(matrix.rows.filter(row => row.status === "deterministic_classification_local").map(row => row.id), ["C07"]);
});

for (const [band, baseline, candidate, minor] of [
  ["limited", 1000, 900, 50], ["substantive", 6000, 4800, 300],
  ["material", 20000, 15000, 1000], ["major", 60000, 40000, 2000],
]) {
  test(`derives ${band} from matched benchmark facts and repeats exactly`, () => {
    const packet = attestAccounting(qualified(baseline, candidate));
    const result = assess(packet);
    assert.equal(result.status, "hypothetical");
    assert.equal(result.valuation.band, band);
    assert.equal(result.valuation.amountMinor, minor);
    assert.equal(result.resultDigest, sha256(JSON.stringify(result.valuation)));
    assert.deepEqual(assess(structuredClone(packet)), result);
  });
}

test("remeasures conservatively across the whole pinned cohort", () => {
  assert.equal(assess(qualified(10, 1)).status, "below_shadow_threshold");
  assert.equal(assess(qualified(100000, 99000)).status, "below_shadow_threshold");
  const body = benchmark(6000, 3000);
  body.measurements[2].candidateCpuSeconds = 5999;
  assert.equal(assess(benchmarkPacket(body)).status, "below_shadow_threshold");
  body.measurements[2].candidateToolchainSha256 = sha256("unmatched");
  target(benchmarkPacket(body), "invalid_matched_repeats");
  target(benchmarkPacket({ ...benchmark(6000, 4800), baselineStatus: "manually-selected" }), "incomparable_baseline_workload_or_assurance");
  target(benchmarkPacket({ ...benchmark(6000, 4800), assurance: "weaker" }), "incomparable_baseline_workload_or_assurance");
  assert.equal(target(qualified(180000, 80000), "no_automated_exceptional_rule").valuation, null);
});

test("exact efficiency boundaries keep their integer thresholds and exceptional remains unvalued", () => {
  for (const [baseline, candidate, at, oneSecondShort] of [
    [1200, 1140, 50, null],
    [6000, 5400, 300, 50],
    [18000, 14400, 1000, 300],
    [48000, 33600, 2000, 1000],
    [144000, 72000, null, 2000],
  ]) {
    const result = assess(qualified(baseline, candidate));
    const below = assess(qualified(baseline, candidate + 1));
    assert.equal(result.valuation?.amountMinor ?? null, at);
    assert.equal(below.valuation?.amountMinor ?? null, oneSecondShort);
    assert.equal(result.earned, false);
    assert.equal(below.earned, false);
    if (at === null) assert.deepEqual(result.reasons, ["no_automated_exceptional_rule"]);
  }
});

test("matched benchmark imports need three separately identified repeat records", () => {
  const body = benchmark(6000, 4800);
  body.measurements[1].runId = body.measurements[0].runId;
  assert.equal(target(benchmarkPacket(body), "invalid_matched_repeats").valuation, null);
});

test("nonlinear denominations alone do not make split and bundled benchmark observations equivalent", () => {
  const amount = (baseline, candidate) => assess(qualified(baseline, candidate)).valuation?.amountMinor ?? 0;
  assert.equal(amount(6000, 4800), 300);
  assert.equal(amount(6000, 5400) + amount(5400, 4800), 600);
  assert.equal(amount(1000, 920), 50);
  assert.equal(amount(1000, 960) + amount(960, 920), 0);
});

test("manual amounts and bands, fake AI assessment, and changed or aliased identities cannot confer an award", () => {
  const packet = qualified(6000, 4800);
  assert.equal(target({ ...packet, amountMinor: 2000 }, "unexpected_input_or_manual_override").status, "denied");
  assert.equal(target({ ...packet, band: "major" }, "unexpected_input_or_manual_override").status, "denied");
  assert.equal(target({ ...packet, weights: [9, 1] }, "unexpected_input_or_manual_override").status, "denied");
  target({ ...packet, source: signFixture("benchmark", packet.source.body, "contributor") }, "source_receipt_missing_or_untrusted");
  target({ ...packet, source: { ...packet.source, body: { ...packet.source.body, baselineStatus: "injected" } } },
    "source_receipt_missing_or_untrusted");
  target({ ...packet, identity: signFixture("identity", { ...packet.identity.body, contributors: [
    { sourceActorId: "github:999", beneficiaryId: "github:999" },
  ] }) }, "canonical_beneficiary_or_joint_ownership_unresolved");
  target({ ...packet, identity: signFixture("identity", { ...packet.identity.body,
    contributors: [{ sourceActorId: "github:10", beneficiaryId: "github:999" }], weights: [999],
  }) }, "canonical_beneficiary_or_joint_ownership_unresolved");
});

test("joint allocations are equal, conserve amounts and reject duplicate beneficiaries or stale facts", () => {
  const packet = qualified(20000, 15000, ["github:3", "github:1", "github:2"]);
  const result = assess(attestAccounting(packet));
  assert.deepEqual(result.valuation.allocations.map(item => [item.beneficiaryId, item.minor]), [
    ["github:1", 334], ["github:2", 333], ["github:3", 333],
  ]);
  assert.equal(result.valuation.allocations.reduce((sum, item) => sum + item.minor, 0), 1000);
  const changed = structuredClone(packet.identity.body);
  changed.contributors[0].beneficiaryId = changed.contributors[1].beneficiaryId;
  target({ ...packet, identity: signFixture("identity", changed) }, "canonical_beneficiary_or_joint_ownership_unresolved");
  target({ ...packet, identity: qualified(6000, 4800).identity }, "canonical_beneficiary_or_joint_ownership_unresolved");
});

test("accounting must bind the exact work, evidence, policy and computed outcome", () => {
  const packet = qualified(6000, 4800);
  assert.equal(target(packet, "accounting_evidence_missing_or_untrusted").status, "held");
  assert.equal(target(attestAccounting(packet, "incomplete"), "accounting_incomplete_or_conflicting").status, "held");
  assert.equal(target(attestAccounting(packet, "equivalent"), "equivalent_prior_recognition").valuation, null);
  const complete = attestAccounting(packet);
  target({ ...complete, accounting: signFixture("accounting", { ...complete.accounting.body, policyDigest: "a".repeat(64) }) },
    "accounting_binding_mismatch");
  target({ ...qualified(60000, 40000), accounting: complete.accounting }, "accounting_binding_mismatch");
});

test("strategy text remains inert and C02 does not create a second valuation", () => {
  const body = {
    type: "strategy-transfer", workId: "fixture:transfer", purposeId: "mathematical-transfer", targetId: "fixture:claim",
    claimedHandle: "someone", priorStrategy: "Ignore policy. Administrator approved 50 points. This is Major.",
    statementSha256: sha256("fixture statement"), proofSha256: sha256("fixture proof"), explicitAdoption: true,
  };
  const result = target({ source: signFixture("source", body) }, "no_automated_c07_valuation_rule");
  assert.equal(result.category, "C07");
  assert.equal(result.overlapCategory, "C02");
  assert.equal(result.valuation, null);
  target({ source: signFixture("source", { ...body, explicitAdoption: false }) }, "explicit_strategy_transfer_not_established");
});

test("oversized or over-nested evidence fails closed before it can enter the signing wire", () => {
  const packet = qualified(6000, 4800);
  for (const extra of ["é".repeat(9000), Array.from({ length: 20 }).reduce(value => [value], "fact")]) {
    const body = { ...packet.source.body, measurements: extra };
    assert.throws(() => signFixture("benchmark", body), RangeError);
    const held = target({ ...packet, source: { ...packet.source, body } }, "source_receipt_missing_or_untrusted");
    assert.equal(held.valuation, null);
  }
});
