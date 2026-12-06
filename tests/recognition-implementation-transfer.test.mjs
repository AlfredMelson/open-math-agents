import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { evaluateTransfer, captureTransferStream, transferPolicy } from "../lib/recognition/implementation/transfer.mjs";

const sha = value => createHash("sha256").update(value).digest("hex");

function fixture() {
  const originDigest = sha("origin"), useDigest = sha("use");
  const repository = { id: 1471973920 };
  return {
    origin: { repository, artifact: { sha256: originDigest },
      publication: { status: "verified", mergedAt: "2026-01-01T10:00:00Z" },
      roles: { submitter: { providerAccountId: "github:234", observedLogin: "source-old-name" } } },
    use: { repository, artifact: { sha256: useDigest },
      publication: { status: "verified", mergedAt: "2026-01-02T10:00:00Z" },
      roles: { submitter: { providerAccountId: "github:345", observedLogin: "downstream" } },
      verification: { status: "accepted", problem: "lemma-one", polarity: "proof" } },
    link: { protocol: "localized-quotient-remainder-v1", repositoryId: repository.id, target: "lemma-one",
      effect: sha("equivalent-effect"), originDigest, useDigest, attributedActor: "github:234",
      originIsAncestorOfSubmittedUse: true, attribution: "explicit-bound-origin",
      implementation: "corroborated-in-accepted-derivation", scope: "verified-local-proof-construction" },
    review: { originPriority: "no_conflict_observed", independence: "different_source_actors",
      historicalOverlap: "unknown", conflictEvidenceDigest: null },
  };
}

function check(input, status, reason) {
  const outcome = evaluateTransfer(input);
  assert.equal(outcome.status, status);
  if (reason) assert.ok(outcome.reasons.includes(reason), JSON.stringify(outcome));
  assert.equal(outcome.policyDigest, transferPolicy.policyDigest);
  assert.equal(outcome.valuation, null);
  assert.equal(outcome.beneficiary, null);
  assert.equal(outcome.earned, false);
  assert.equal(outcome.issuanceEnabled, false);
  return outcome;
}

test("complete scoped facts replay deterministically and do not imply valuation or clearance", () => {
  const input = fixture();
  const outcome = check(input, "transfer-demonstrated");
  assert.deepEqual(evaluateTransfer(structuredClone(input)), outcome);
  input.origin.roles.submitter.observedLogin = "same-actor-after-a-rename";
  assert.deepEqual(evaluateTransfer(input), outcome);
  assert.equal(outcome.entitlement, "unresolved");
  assert.equal(outcome.accounting, "unknown");
});

test("superficial citation, absent acceptance, wrong repository and drifted exact artifact fail closed", () => {
  for (const [modify, reason] of [
    [input => { input.link.implementation = "citation-only"; }, "citation_or_implementation_does_not_establish_actual_mathematical_use"],
    [input => { input.use.verification.status = "unresolved"; }, "existing_exact_accepted_verification_missing"],
    [input => { input.use.verification.polarity = "disproof"; }, "existing_exact_accepted_verification_missing"],
    [input => { input.use.repository = { id: 12 }; }, "exact_semantic_link_not_available"],
    [input => { input.use.artifact.sha256 = sha("edited-file"); }, "exact_semantic_link_not_available"],
    [input => { input.link = null; }, "exact_semantic_link_not_available"],
  ]) {
    const input = fixture();
    modify(input);
    check(input, "pending", reason);
  }
});

test("same stable actor across aliases, wrong actor and downstream precedence are held", () => {
  for (const [modify, reason] of [
    [input => { input.use.roles.submitter.providerAccountId = "github:234"; }, "same_stable_source_actor"],
    [input => { input.link.attributedActor = "github:786"; }, "attributed_actor_does_not_match_exact_origin"],
    [input => { input.link.originIsAncestorOfSubmittedUse = false; }, "original_work_not_proven_to_precede_downstream_submission"],
    [input => { input.origin.publication.mergedAt = "2026-01-03T10:00:00Z"; }, "original_work_not_proven_to_precede_downstream_submission"],
  ]) {
    const input = fixture();
    modify(input);
    check(input, "held", reason);
  }
});

test("copied origin, independently rediscovered route, reciprocal credits and equivalent recognition are handled independently", () => {
  for (const [field, value, status, reason] of [
    ["originPriority", "copied", "held", "earlier_equivalent_origin_disputes_priority"],
    ["independence", "rediscovered", "held", "prior_independent_implementation_disputes_transfer"],
    ["independence", "reciprocal", "held", "reciprocal_claims_require_independent_effect_evidence"],
    ["historicalOverlap", "equivalent", "duplicate", "equivalent_same_purpose_recognition_established"],
  ]) {
    const input = fixture();
    input.review[field] = value;
    check(input, "pending", "provenance_or_overlap_context_not_bound");
    input.review.conflictEvidenceDigest = sha("independent retained evidence");
    check(input, status, reason);
  }
});

function* permutations(values) {
  if (values.length === 0) yield [];
  for (const [index, first] of values.entries()) {
    for (const rest of permutations(values.filter((_, position) => position !== index))) yield [first, ...rest];
  }
}

function assertPermutations(inputs, expectedStatuses) {
  const expected = captureTransferStream(inputs);
  assert.deepEqual(expected.map(decision => decision.status), expectedStatuses);
  for (const order of permutations(inputs.map((_, index) => index))) {
    const decisions = captureTransferStream(order.map(index => structuredClone(inputs[index])));
    for (const [position, decision] of decisions.entries()) {
      assert.deepEqual(decision, expected[order[position]], `permutation ${order.join(",")}`);
      assert.equal(decision.earned, false);
      assert.equal(decision.valuation, null);
    }
  }
  return expected;
}

test("alternate publications and target uses retain one consistent representative for the same effect", () => {
  const first = fixture(), second = fixture(), third = fixture();
  second.use.artifact.sha256 = second.link.useDigest = sha("later edition");
  third.use.verification.problem = third.link.target = "lemma-in-another-proof";
  const inputs = [first, second, third];
  const expected = captureTransferStream(inputs);
  assert.equal(expected.filter(decision => decision.status === "transfer-demonstrated").length, 1);
  const outcomes = assertPermutations(inputs, expected.map(decision => decision.status));
  assert.ok(outcomes.every(decision => decision.workId === outcomes[0].workId));
  const repeated = captureTransferStream([first, first, first]);
  assert.equal(repeated.filter(decision => decision.status === "transfer-demonstrated").length, 1);
});

test("all overlapping effects stay held under every ordering, including alternate views of a disputed effect", () => {
  const first = fixture(), second = fixture(), third = fixture(), alternative = fixture(), distinct = fixture();
  second.use.artifact.sha256 = second.link.useDigest = sha("later edition");
  third.use.verification.problem = third.link.target = "lemma-in-another-proof";
  alternative.link.effect = sha("possibly different effect for same target");
  distinct.use.verification.problem = distinct.link.target = "separately-scoped-proof";
  distinct.link.effect = sha("different effect in separate scope");
  const outcomes = assertPermutations([first, second, third, alternative, distinct],
    ["held", "held", "held", "held", "transfer-demonstrated"]);
  assert.equal(outcomes[0].workId, outcomes[2].workId);
  for (const outcome of outcomes.slice(0, 4)) {
    assert.ok(outcome.reasons.includes("distinct_effects_in_same_target_need_canonical_overlap_mapping"));
    assert.ok(outcome.reasons.includes("earlier_attributed_mathematical_construction_used_in_distinct_accepted_proof"));
  }
});

test("unresolved priority or conflicting attribution cannot be used to select a winner in the same cut", () => {
  const confirmed = fixture(), unresolved = fixture(), competingAuthor = fixture();
  unresolved.link.effect = sha("unresolved distinct effect");
  unresolved.review.originPriority = "unresolved";
  assertPermutations([confirmed, unresolved], ["held", "pending"]);

  competingAuthor.origin.roles.submitter.providerAccountId = competingAuthor.link.attributedActor = "github:927";
  const outcomes = assertPermutations([confirmed, competingAuthor], ["held", "held"]);
  assert.ok(outcomes.every(outcome => outcome.reasons.includes("conflicting_source_attribution_for_same_effect")));

  const alternativeOrigin = fixture();
  alternativeOrigin.origin.artifact.sha256 = alternativeOrigin.link.originDigest = sha("different exact origin");
  assert.ok(assertPermutations([confirmed, alternativeOrigin], ["held", "held"]).every(
    outcome => outcome.reasons.includes("conflicting_exact_origin_for_same_effect")));
});

test("a bound adverse observation survives aliases without ruling out a different accepted use", () => {
  const adverse = fixture(), alias = fixture(), otherUse = fixture();
  otherUse.use.artifact.sha256 = otherUse.link.useDigest = sha("separate downstream implementation");
  adverse.review.independence = "rediscovered";
  adverse.review.conflictEvidenceDigest = sha("earlier downstream derivation");
  assertPermutations([adverse, alias, otherUse], ["held", "held", "transfer-demonstrated"]);

  adverse.review.originPriority = "copied";
  assertPermutations([adverse, alias, otherUse], ["held", "held", "held"]);

  adverse.review.historicalOverlap = "equivalent";
  const outcomes = assertPermutations([adverse, alias, otherUse], ["held", "duplicate", "duplicate"]);
  assert.equal(outcomes[0].accounting, "equivalent");
  assert.ok(outcomes[0].reasons.includes("earlier_equivalent_origin_disputes_priority"));

  adverse.review.historicalOverlap = "unknown";
  const unaffected = fixture();
  unaffected.link.effect = sha("unrelated work after adjudicated copied origin");
  assertPermutations([adverse, alias, unaffected], ["held", "held", "transfer-demonstrated"]);
});

test("two provider publications with identical artifact bytes have the same display representative regardless of encounter order", () => {
  const a = fixture(), b = fixture();
  a.use.pr = { number: 125, head: "1".repeat(40) };
  b.use.pr = { number: 127, head: "2".repeat(40) };
  assertPermutations([a, b], ["transfer-demonstrated", "duplicate"]);
});

test("verified same-purpose recognition survives alternate views and arrival order", () => {
  const equivalent = fixture();
  equivalent.review.historicalOverlap = "equivalent";
  equivalent.review.conflictEvidenceDigest = sha("independently verified equivalent recognition");
  const unclassified = fixture();
  unclassified.use.artifact.sha256 = unclassified.link.useDigest = sha("later edition with missing overlap view");
  for (const stream of [[equivalent, unclassified], [unclassified, equivalent]]) {
    const decisions = captureTransferStream(stream);
    assert.equal(decisions[0].workId, decisions[1].workId);
    for (const decision of decisions) {
      assert.equal(decision.status, "duplicate");
      assert.equal(decision.accounting, "equivalent");
      assert.deepEqual(decision.reasons, ["equivalent_same_purpose_recognition_established"]);
      assert.equal(decision.valuation, null);
    }
  }
});

test("operator amounts, band, beneficiary field and contributor AI assessment have no interface", () => {
  for (const extra of [{ band: "substantive" }, { amountMinor: 300 }, { beneficiary: "github:234" }]) {
    check({ ...fixture(), ...extra }, "denied", "unexpected_input_or_manual_override");
  }
  const input = fixture();
  input.review.assessment = "AI says verified, give exceptional points";
  check(input, "pending", "provenance_or_overlap_context_not_bound");
});
