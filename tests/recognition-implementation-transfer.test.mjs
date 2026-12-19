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
      publication: { status: "verified", mergedAt: "2026-01-01T10:00:00Z",
        admittedFrom: "2025-12-31T09:00:00Z", admittedThrough: "2025-12-31T09:05:00Z" },
      roles: { submitter: { providerAccountId: "github:234", observedLogin: "source-old-name" } } },
    use: { repository, artifact: { sha256: useDigest },
      publication: { status: "verified", mergedAt: "2026-01-02T10:00:00Z",
        admittedFrom: "2026-01-01T12:00:00Z", admittedThrough: "2026-01-01T12:05:00Z" },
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
    [input => { input.origin.publication.admittedThrough = "2026-01-01T12:00:00Z"; }, "original_work_not_proven_to_precede_downstream_submission"],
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

test("a new route, publication or target use cannot multiply the same effect", () => {
  const first = fixture(), second = fixture(), third = fixture(), alternative = fixture();
  second.use.artifact.sha256 = second.link.useDigest = sha("later edition");
  third.use.verification.problem = third.link.target = "lemma-in-another-proof";
  alternative.link.effect = sha("possibly different effect for same target");
  const sameEffect = captureTransferStream([first, second, third]);
  assert.deepEqual(sameEffect, captureTransferStream(structuredClone([first, second, third])));
  assert.deepEqual(sameEffect.map(outcome => outcome.status), ["transfer-demonstrated", "duplicate", "duplicate"]);
  assert.equal(sameEffect[0].workId, sameEffect[2].workId);
  // A colliding effect on the same target holds every entry on that target, whichever arrives first.
  for (const colliding of [[first, alternative], [alternative, first]]) {
    const outcomes = captureTransferStream(colliding);
    assert.deepEqual(outcomes.map(outcome => outcome.status), ["held", "held"]);
    assert.ok(outcomes.every(outcome => outcome.reasons.includes("distinct_effects_in_same_target_need_canonical_overlap_mapping")));
  }
});

const permutations = a => a.length < 2 ? [a] : a.flatMap((x, i) => permutations(a.filter((_, j) => j !== i)).map(p => [x, ...p]));
const creditedBy = outcomes => outcomes.filter(o => o.status === "transfer-demonstrated").map(o => [o.workId, o.sourceActor]).sort().join("|");

test("arrival order never changes which work, actor or target is credited", () => {
  const first = fixture(), second = fixture(), third = fixture(), alternative = fixture();
  second.use.artifact.sha256 = second.link.useDigest = sha("later edition");
  third.use.verification.problem = third.link.target = "lemma-in-another-proof";
  alternative.link.effect = sha("possibly different effect for same target");
  const inputs = [first, second, third, alternative];
  const expected = creditedBy(captureTransferStream(inputs));
  for (const order of permutations(inputs)) {
    const outcomes = captureTransferStream(order);
    assert.equal(creditedBy(outcomes), expected);
    // first, second and alternative share the colliding target; third reaches the same work on another target.
    const expectedStatus = new Map([[first, "held"], [second, "held"], [third, "transfer-demonstrated"], [alternative, "held"]]);
    assert.deepEqual(outcomes.map(o => o.status), order.map(input => expectedStatus.get(input)));
  }
});

test("the same effect claimed for two origin actors is held instead of crediting the first to arrive", () => {
  const a = fixture(), b = fixture();
  b.origin.artifact.sha256 = b.link.originDigest = sha("another origin with the same effect");
  b.origin.roles.submitter = { providerAccountId: "github:456", observedLogin: "another-source" };
  b.link.attributedActor = "github:456";
  b.use.artifact.sha256 = b.link.useDigest = sha("another downstream use");
  for (const order of [[a, b], [b, a]]) {
    const outcomes = captureTransferStream(order);
    assert.equal(outcomes[0].workId, outcomes[1].workId);
    assert.deepEqual(outcomes.map(o => o.status), ["held", "held"]);
    assert.ok(outcomes.every(o => o.reasons.includes("same_effect_attributed_to_distinct_origin_actors")));
  }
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

test("an origin submitted first is not displaced because it was merged after the downstream proof", () => {
  const input = fixture();
  input.origin.publication.mergedAt = "2026-01-03T10:00:00Z";
  check(input, "transfer-demonstrated");
  for (const field of ["admittedFrom", "admittedThrough"]) {
    for (const record of ["origin", "use"]) {
      const missing = fixture();
      delete missing[record].publication[field];
      check(missing, "pending", "admission_intervals_missing");
    }
  }
  const inverted = fixture();
  inverted.origin.publication.admittedFrom = "2025-12-31T10:00:00Z";
  check(inverted, "pending", "admission_intervals_missing");
});

test("seeded transfer streams: arrival order never changes credited work, actor or any entry's outcome", () => {
  let seed = 228017;
  const random = () => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed / 2147483648; };
  const pick = a => a[Math.floor(random() * a.length)];
  const captured = s => s === "duplicate" ? "transfer-demonstrated" : s; // which replay is the representative is positional
  let credited = 0, held = 0;
  for (let scenario = 0; scenario < 120; scenario++) {
    const inputs = Array.from({ length: 2 + Math.floor(random() * 3) }, (_, i) => {
      const input = fixture(), originActor = pick(["github:234", "github:456"]);
      input.use.artifact.sha256 = input.link.useDigest = sha(`use ${scenario} ${i}`);
      input.origin.roles.submitter.providerAccountId = input.link.attributedActor = originActor;
      input.link.effect = sha(`effect ${scenario} ${pick(["e1", "e2"])}`);
      input.use.verification.problem = input.link.target = pick(["lemma-one", "lemma-two"]);
      if (random() < 0.15) { input.review.historicalOverlap = "equivalent"; input.review.conflictEvidenceDigest = sha("equivalent " + scenario); }
      return input;
    });
    const outcomeOf = order => new Map(captureTransferStream(order).map((o, i) => [order[i], [captured(o.status), captured(o.status) === "transfer-demonstrated" ? "" : o.reasons.join(), o.workId, o.sourceActor]]));
    const expected = outcomeOf(inputs), expectedCredit = creditedBy(captureTransferStream(inputs));
    for (const order of permutations(inputs)) {
      const got = outcomeOf(order);
      for (const input of inputs) assert.deepEqual(got.get(input), expected.get(input), `scenario ${scenario}`);
      assert.equal(creditedBy(captureTransferStream(order)), expectedCredit, `scenario ${scenario}`);
    }
    for (const [status] of expected.values()) status === "held" ? held++ : status === "transfer-demonstrated" && credited++;
  }
  assert.ok(credited >= 20 && held >= 20, `credited ${credited}, held ${held}`);
});

test("admission intervals: touching or overlapping windows are not proof of precedence", () => {
  for (const [originThrough, useFrom] of [["2026-01-01T12:00:00Z", "2026-01-01T12:00:00Z"], ["2026-01-01T12:03:00Z", "2026-01-01T12:00:00Z"]]) {
    const input = fixture();
    input.origin.publication.admittedThrough = originThrough;
    input.use.publication.admittedFrom = useFrom;
    check(input, "held", "original_work_not_proven_to_precede_downstream_submission");
  }
  const garbage = fixture();
  garbage.use.publication.admittedFrom = "not a time";
  check(garbage, "pending", "admission_intervals_missing");
});
