import assert from "node:assert/strict";
import { generateKeyPairSync } from "node:crypto";
import test from "node:test";
import { factDigest, sha256, signedFact } from "../lib/recognition/automated/evaluate.mjs";
import { evaluateMathematicalOutcome, evaluateQualifiedMathematicalOutcome } from "../lib/recognition/implementation/mathematical-valuation.mjs";
import { makeQualifiedMathematicalFixture } from "./fixtures/recognition-mathematical-cases.mjs";

const kinds = ["mathematical-calibration-approval", "mathematical-effect-frontier", "verified-mathematical-effect"];
const authorities = kinds.map(kind => ({ kind, ...generateKeyPairSync("ed25519") }));
const trust = new Map(authorities.map(({ kind, publicKey }, index) => [`test:${index}`, { kind, publicKey, validFrom: 1, validThrough: 30, revokedAt: null }]));
const sign = (index, body, key = authorities[index].privateKey) =>
  signedFact(`test:${index}`, kinds[index], body, key);

const units = ["one", "two", "three", "four", "five"].map(sha256).sort();
const scopeDigest = sha256("predefined effect scope");
const statementDigest = sha256("exact full statement");
const routeCases = [
  ["complete-proof", "proves-exact-claim", statementDigest, null],
  ["complete-proof", "refutes-exact-claim", statementDigest, null],
  ["partial-result", "establishes-proper-subscope", sha256("strict partial statement"), null],
  ["reusable-lemma", "discharges-verified-obligations", sha256("standalone lemma"), null],
  ["research-transfer", "independently-discharge-by-verified-transfer", sha256("post-transfer theorem"), sha256("original research")],
];
const cohorts = {
  developmentDigest: sha256("development cohort"),
  calibrationDigest: sha256("separate calibration cohort"),
  holdoutDigest: sha256("sealed holdout"),
  adversarialDigest: sha256("adversarial controls"),
};
const schema = "lts.mathematical-valuation.v1";
const contract = { schema, revision: "fixture-0.1.0", domainDigest: sha256("synthetic comparable domain"), ...cohorts,
  // These deliberately fictional thresholds exercise the conversion. They are not approved mathematical rates.
  rules: [...new Set(routeCases.map(([route]) => route))].map(route => ({ route, exceptionalFrom: 5, thresholds: [
    { minimum: 1, band: "limited" }, { minimum: 2, band: "substantive" },
    { minimum: 3, band: "material" }, { minimum: 4, band: "major" },
  ] })),
};

function configuration(overrides = {}) {
  const contractBytes = Buffer.from(JSON.stringify({ ...contract, ...overrides }));
  const policyDigest = sha256(contractBytes);
  const authorizationDigest = sha256("fictional authorization separate from evidence");
  const validationDigest = sha256("fictional independent cohort result");
  const calibrationApproval = sign(0, { contractDigest: policyDigest, authorizationDigest, validationDigest, activationOrdinal: 12 });
  return { contractBytes, policyDigest, calibrationApproval, trust, asOf: 15 };
}

function receipts(config, routeCase, { frontier: extra = {}, outcome: more = {} } = {}) {
  const [route, relation, claim, transferSourceDigest] = routeCase;
  const frontier = sign(1, { contractDigest: config.policyDigest, effectScopeDigest: scopeDigest, statementDigest,
    route, ordinal: 9, units, before: units.slice(0, 1), ...extra });
  const result = { frontierDigest: factDigest(frontier), scopeDigest, route, relation, ordinal: 13,
    statementDigest: claim, artifactDigest: sha256("checked release"), verificationDigest: sha256("existing verdict"),
    transferSourceDigest, after: route === "complete-proof" ? units : units.slice(0, 3), ...more };
  return { frontier, outcome: sign(2, result) };
}

test("all priority routes compute scoped mathematical valuations under the synthetic authorized contract", () => {
  const config = configuration();
  const ids = new Set();
  for (const routeCase of routeCases) {
    const packet = receipts(config, routeCase);
    const observed = evaluateMathematicalOutcome(packet, config);
    const complete = routeCase[0] === "complete-proof";
    assert.equal(observed.status, "hypothetical");
    assert.equal(observed.valuation.amountMinor, complete ? 2000 : 300);
    assert.deepEqual(observed.newlyVerifiedUnits, units.slice(1, complete ? 5 : 3));
    assert.deepEqual(evaluateMathematicalOutcome(packet, config), observed);
    assert.equal(observed.earned, false);
    assert.equal(observed.issuanceEnabled, false);
    ids.add(observed.effectId);
  }
  assert.equal(ids.size, 1, "category and proof polarity do not mint a second canonical effect");
  const distinct = configuration({ domainDigest: sha256("another independently fixed domain") });
  assert.equal(evaluateMathematicalOutcome(receipts(distinct, routeCases[0]), distinct).effectId, [...ids][0],
    "switching the comparison domain for the same effect does not mint a different key");
  const otherScopeDigest = sha256("independently distinct mathematical effect");
  const otherEffect = receipts(config, routeCases[0], { frontier: { effectScopeDigest: otherScopeDigest },
    outcome: { scopeDigest: otherScopeDigest } });
  assert.notEqual(evaluateMathematicalOutcome(otherEffect, config).effectId, [...ids][0]);
});

test("authorizations and cohort seals are required independently of the verified mathematical source", () => {
  const config = configuration();
  const packet = receipts(config, routeCases[0]);
  assert.equal(evaluateMathematicalOutcome(packet).reason, "authorized_mathematical_policy_missing");
  assert.equal(evaluateMathematicalOutcome(packet, { ...config, policyDigest: sha256("substituted policy") }).valuation, null);
  assert.equal(evaluateMathematicalOutcome(packet, { ...config, calibrationApproval: null }).reason,
    "independent_calibration_and_holdout_approval_missing");
  const cohortMixup = configuration({ holdoutDigest: cohorts.developmentDigest });
  assert.throws(() => evaluateMathematicalOutcome(receipts(cohortMixup, routeCases[0]), cohortMixup), /Independent cohort digests/);
  const upgraded = configuration({ revision: "fixture-0.2.0" });
  assert.equal(evaluateMathematicalOutcome(packet, upgraded).valuation, null);
  assert.equal(evaluateMathematicalOutcome(packet, { ...config, asOf: 12 }).valuation, null);
  assert.equal(evaluateMathematicalOutcome(receipts(config, routeCases[0], { outcome: { ordinal: 11 } }), config).valuation, null);

  const sameKeyTrust = new Map(trust);
  sameKeyTrust.set("test:2", { ...trust.get("test:2"), publicKey: authorities[0].publicKey });
  const signedWithApprovalKey = { ...packet, outcome: sign(2, packet.outcome.body, authorities[0].privateKey) };
  assert.equal(evaluateMathematicalOutcome(signedWithApprovalKey, { ...config, trust: sameKeyTrust }).valuation, null);
  const revokedTrust = new Map(trust);
  revokedTrust.set("test:1", { ...trust.get("test:1"), revokedAt: 14 });
  assert.equal(evaluateMathematicalOutcome(packet, { ...config, trust: revokedTrust }).reason,
    "authenticated_comparable_frontier_missing");
});

test("approved scopes distinguish additional outcomes from recitations and reject arbitrary valuation inputs", () => {
  const config = configuration();
  for (const outcome of [
    { relation: "cites-source-only" },
    { transferSourceDigest: sha256("checked release") },
    { after: [sha256("unapproved scope")] },
    { after: [units[1], units[2]] },
    { after: [units[0], units[1], units[1]] },
    { band: "major" },
    { amountMinor: 2000 },
    { scopeDigest: sha256("unapproved work identity") },
    { route: "reusable-lemma", relation: "discharges-verified-obligations", transferSourceDigest: null },
  ]) assert.equal(evaluateMathematicalOutcome(receipts(config, routeCases[4], { outcome }), config).valuation, null);
  const route = routeCases[3];
  const repeated = receipts(config, route, { frontier: { before: units.slice(0, 3) } });
  assert.equal(evaluateMathematicalOutcome(repeated, config).reason, "no_new_verified_mathematical_scope");
  const shrinking = receipts(config, routeCases[0], { outcome: { after: units.slice(0, 3) } });
  assert.equal(evaluateMathematicalOutcome(shrinking, config).reason, "complete_claim_domain_not_established");
  const substituted = receipts(config, routeCases[0], { outcome: { statementDigest: sha256("different theorem") } });
  assert.equal(evaluateMathematicalOutcome(substituted, config).reason, "complete_claim_domain_not_established");
  const bundled = receipts(config, routeCases[2], { outcome: { after: units } });
  assert.equal(evaluateMathematicalOutcome(bundled, config).reason, "proper_partial_scope_not_established");
  const priorPartial = receipts(config, routeCases[0], { frontier: { before: units.slice(0, 3) } });
  assert.equal(evaluateMathematicalOutcome(priorPartial, config).valuation.amountMinor, 300);
  const oneExtra = receipts(config, route, { outcome: { after: units.slice(0, 2) } });
  assert.equal(evaluateMathematicalOutcome(oneExtra, config).valuation.amountMinor, 50);
  const threeExtra = receipts(config, route, { outcome: { after: units.slice(0, 4) } });
  assert.equal(evaluateMathematicalOutcome(threeExtra, config).valuation.amountMinor, 1000);
  const exceptional = receipts(config, routeCases[0], { frontier: { before: [] } });
  assert.equal(evaluateMathematicalOutcome(exceptional, config).reason, "no_calibrated_exceptional_mathematical_rule");
  assert.equal(evaluateMathematicalOutcome(exceptional, config).valuation, null);
});

test("precommitted comparisons converge across alternate formalizations, known decompositions and redundant lemmas", () => {
  const fixture = makeQualifiedMathematicalFixture();
  for (const [name, { scope }] of Object.entries(fixture.cases)) {
    const normal = evaluateQualifiedMathematicalOutcome(fixture.packet(name), fixture.config);
    const [baselineAlias, redundantLemma, bundled] = scope.aliases.map(alias => alias.digest);
    const alternative = fixture.packet(name, {
      frontier: { before: [baselineAlias, ...scope.before] },
      outcome: {
        statementDigest: scope.equivalentStatements[1], artifactDigest: sha256(`different checked formalization:${name}`),
        after: [bundled, redundantLemma, ...scope.after.toReversed(), redundantLemma],
      },
    });
    const represented = evaluateQualifiedMathematicalOutcome(alternative, fixture.config);
    assert.equal(normal.status, "hypothetical");
    assert.equal(represented.status, normal.status);
    for (const key of ["effectId", "scopeDigest", "targetId", "impactUnits", "comparisonDigest", "newlyVerifiedUnits"]) {
      assert.deepEqual(represented[key], normal[key]);
    }
    assert.equal(represented.valuation.amountMinor, normal.valuation.amountMinor);
    assert.equal(represented.valuation.band, normal.valuation.band);
    assert.notEqual(represented.valuation.evidenceDigest, normal.valuation.evidenceDigest);
  }
  const reversion = makeQualifiedMathematicalFixture({ revision: "fixture-math-qualified-2" });
  const result = evaluateQualifiedMathematicalOutcome(fixture.packet("proof"), fixture.config);
  const next = evaluateQualifiedMathematicalOutcome(reversion.packet("proof"), reversion.config);
  assert.notEqual(next.valuation.policyDigest, result.valuation.policyDigest);
  assert.equal(next.effectId, result.effectId);
  assert.equal(next.comparisonDigest, result.comparisonDigest);
});

test("opposite witnessed outcomes share the same work key but remain a comparison conflict", () => {
  const fixture = makeQualifiedMathematicalFixture();
  const proof = evaluateQualifiedMathematicalOutcome(fixture.packet("proof"), fixture.config);
  const refutation = evaluateQualifiedMathematicalOutcome(
    fixture.packet("proof", { outcome: { relation: "refutes-exact-claim" } }), fixture.config);
  assert.equal(proof.status, "hypothetical");
  assert.equal(refutation.status, "hypothetical");
  assert.equal(proof.effectId, refutation.effectId);
  assert.deepEqual(proof.newlyVerifiedUnits, refutation.newlyVerifiedUnits);
  assert.notEqual(proof.comparisonDigest, refutation.comparisonDigest);
});

test("qualified comparisons refuse newly chosen scope, chronology, representation or valuation inputs", () => {
  const fixture = makeQualifiedMathematicalFixture();
  const { scope } = fixture.cases.proof;
  const cases = [
    [{ frontier: { route: "reusable-lemma" } }, "frontier_outside_precommitted_comparison_scope"],
    [{ frontier: { effectScopeDigest: sha256("personally negotiated scope") } }, "frontier_outside_precommitted_comparison_scope"],
    [{ frontier: { units: scope.units.slice(0, 3) } }, "frontier_outside_precommitted_comparison_scope"],
    [{ frontier: { ordinal: 10 } }, "frontier_outside_precommitted_comparison_scope"],
    [{ frontier: { before: [] } }, "frontier_differs_from_precommitted_baseline"],
    [{ frontier: { before: [scope.aliases[2].digest] } }, "frontier_differs_from_precommitted_baseline"],
    [{ outcome: { statementDigest: sha256("unapproved formalization") } }, "statement_representation_outside_precommitted_scope"],
    [{ outcome: { after: [...scope.after, sha256("uncatalogued added lemma")] } }, "noncomparable_or_regressed_scope"],
    [{ outcome: { amountMinor: 9_000 } }, "exact_independently_verified_mathematical_effect_unresolved"],
  ];
  for (const [edits, reason] of cases) {
    const result = evaluateQualifiedMathematicalOutcome(fixture.packet("proof", edits), fixture.config);
    assert.equal(result.reason, reason);
    assert.equal(result.valuation, null);
  }
  const unapproved = makeQualifiedMathematicalFixture({ editRegistry: registry => { registry.registeredOrdinal = 12; } });
  assert.equal(evaluateQualifiedMathematicalOutcome(unapproved.packet("proof"), unapproved.config).reason,
    "comparison_scope_not_precommitted_before_activation");
  const staleRegistry = { ...fixture.config, comparisonRegistryBytes: Buffer.from("{}") };
  assert.equal(evaluateQualifiedMathematicalOutcome(fixture.packet("proof"), staleRegistry).reason,
    "independently_approved_comparison_registry_missing");
  assert.equal(evaluateQualifiedMathematicalOutcome({ ...fixture.packet("proof"), amountMinor: 9_000 }, fixture.config).reason,
    "invalid_mathematical_outcome_packet");
});

test("different submissions or separately labelled scopes cannot split or duplicate one previously scoped achievement", () => {
  const fixture = makeQualifiedMathematicalFixture();
  const { scope } = fixture.cases.proof;
  for (const subset of [scope.after.slice(0, 2), scope.after.slice(0, 3), scope.after.slice(0, 4)]) {
    const result = evaluateQualifiedMathematicalOutcome(fixture.packet("proof", { outcome: { after: subset } }), fixture.config);
    assert.equal(result.reason, "precommitted_mathematical_achievement_not_established");
    assert.equal(result.valuation, null);
  }
  const recitation = evaluateQualifiedMathematicalOutcome(
    fixture.packet("proof", { outcome: { after: scope.before } }), fixture.config);
  assert.equal(recitation.reason, "no_new_verified_mathematical_scope");

  // Give the same delta a different anchor, target and statement with independently
  // signed test inputs. Registry validation rejects actual overlap before valuation.
  const overlapping = makeQualifiedMathematicalFixture({ editRegistry: registry => {
    const [first, second] = registry.scopes;
    second.units = first.units;
    second.before = first.before;
    second.after = first.after;
    second.aliases = [];
  } });
  for (const name of ["proof", "disproof"]) {
    const result = evaluateQualifiedMathematicalOutcome(overlapping.packet(name), overlapping.config);
    assert.equal(result.reason, "invalid_independently_approved_mathematical_configuration");
    assert.equal(result.valuation, null);
  }
  const aliasCollision = makeQualifiedMathematicalFixture({ editRegistry: registry => {
    registry.scopes[1].aliases[0].digest = registry.scopes[0].aliases[0].digest;
  } });
  assert.equal(evaluateQualifiedMathematicalOutcome(aliasCollision.packet("proof"), aliasCollision.config).valuation, null);
});

test("qualified Exceptional uses only the independently activated conversion and exact canonical-unit count", () => {
  const noRate = makeQualifiedMathematicalFixture({ exceptionalFrom: 4 });
  assert.equal(evaluateQualifiedMathematicalOutcome(noRate.packet("proof"), noRate.config).reason,
    "no_calibrated_exceptional_mathematical_rule");

  const calibrated = makeQualifiedMathematicalFixture({ exceptionalFrom: 4, exceptionalRateMinor: 700 });
  const { scope } = calibrated.cases.proof;
  const first = evaluateQualifiedMathematicalOutcome(calibrated.packet("proof"), calibrated.config);
  const second = evaluateQualifiedMathematicalOutcome(calibrated.packet("proof", {
    outcome: { after: [scope.aliases[2].digest, scope.aliases[2].digest], statementDigest: scope.equivalentStatements[0] },
  }), calibrated.config);
  assert.equal(first.status, "hypothetical");
  assert.equal(first.valuation.band, "exceptional");
  assert.equal(first.valuation.amountMinor, 2700);
  assert.equal(second.comparisonDigest, first.comparisonDigest);
  assert.equal(second.valuation.amountMinor, first.valuation.amountMinor);
  assert.equal(first.earned, false);
  assert.equal(first.issuanceEnabled, false);
  const tooLarge = makeQualifiedMathematicalFixture({ exceptionalFrom: 4, exceptionalRateMinor: Number.MAX_SAFE_INTEGER });
  assert.equal(evaluateQualifiedMathematicalOutcome(tooLarge.packet("proof"), tooLarge.config).reason,
    "exceptional_mathematical_amount_exceeds_exact_range");
});

test("open-outcome contracts value unexpected claims and attained subsets inside calibrated domains", () => {
  const fixture = makeQualifiedMathematicalFixture({ openOutcome: true });
  const registry = JSON.parse(fixture.config.comparisonRegistryBytes);
  assert.equal(registry.schema, "lts.mathematical-comparison-registry.v2");
  assert.ok(registry.scopes.every(scope => !Object.hasOwn(scope, "after")));
  for (const [name, { scope }] of Object.entries(fixture.cases)) {
    const complete = scope.route === "complete-proof";
    const after = complete ? scope.units : scope.units.slice(0, 4);
    const statementDigest = sha256(`unexpected independently verified theorem:${name}`);
    const result = evaluateQualifiedMathematicalOutcome(fixture.packet(name, {
      outcome: { statementDigest, after },
    }), fixture.config);
    assert.equal(result.status, "hypothetical");
    assert.equal(result.valuation.amountMinor, complete ? 2000 : 1000);
    assert.equal(result.impactUnits, after.length - scope.before.length);
    assert.equal(result.earned, false);
  }
  const calibrated = makeQualifiedMathematicalFixture({ openOutcome: true, exceptionalFrom: 4, exceptionalRateMinor: 730 });
  const exceptional = evaluateQualifiedMathematicalOutcome(calibrated.packet("disproof", {
    outcome: { statementDigest: sha256("unexpected independently verified refutation") },
  }), calibrated.config);
  assert.equal(exceptional.valuation.band, "exceptional");
  assert.equal(exceptional.valuation.amountMinor, 2730);
});

test("open comparison aliases retain canonical achievement and different attainable deltas cannot create separate effects", () => {
  const fixture = makeQualifiedMathematicalFixture({ openOutcome: true });
  const { scope, after } = fixture.cases.lemma;
  const first = evaluateQualifiedMathematicalOutcome(fixture.packet("lemma", {
    outcome: { statementDigest: sha256("first verified formalization of unexpected lemma") },
  }), fixture.config);
  const alt = evaluateQualifiedMathematicalOutcome(fixture.packet("lemma", {
    outcome: { statementDigest: sha256("alternate verified formalization of unexpected lemma"),
      artifactDigest: sha256("alternate checked artifact"), after: [scope.aliases[2].digest, ...after.toReversed()] },
    comparison: { after },
  }), fixture.config);
  assert.equal(first.status, "hypothetical");
  assert.equal(alt.status, "hypothetical");
  for (const key of ["effectId", "scopeDigest", "targetId", "achievementDigest", "impactUnits", "comparisonDigest"]) {
    assert.equal(alt[key], first[key]);
  }
  assert.equal(alt.valuation.amountMinor, first.valuation.amountMinor);
  assert.notEqual(alt.valuation.evidenceDigest, first.valuation.evidenceDigest);

  const different = evaluateQualifiedMathematicalOutcome(fixture.packet("lemma", {
    outcome: { after: scope.units.slice(0, 4) },
  }), fixture.config);
  assert.equal(different.status, "hypothetical");
  assert.equal(different.effectId, first.effectId);
  assert.notEqual(different.comparisonDigest, first.comparisonDigest);
  assert.notEqual(different.valuation.amountMinor, first.valuation.amountMinor);
});

test("open comparisons require a separately trusted exact witness and a route-complete result", () => {
  const fixture = makeQualifiedMathematicalFixture({ openOutcome: true });
  const { scope } = fixture.cases.proof;
  const { frontier, outcome, comparison } = fixture.packet("proof");
  const invalid = [
    { frontier, outcome },
    { frontier, outcome, comparison: { ...comparison, signature: outcome.signature } },
    fixture.packet("proof", { comparison: { scopeDigest: sha256("foreign scope") } }),
    fixture.packet("proof", { comparison: { outcomeDigest: sha256("unrelated certified theorem") } }),
    fixture.packet("proof", { comparison: { after: scope.units.slice(0, 4) } }),
    fixture.packet("proof", { comparison: { amountMinor: 1000 } }),
  ];
  for (const packet of invalid) {
    const result = evaluateQualifiedMathematicalOutcome(packet, fixture.config);
    assert.equal(result.reason, "independent_open_mathematical_comparison_unresolved");
    assert.equal(result.valuation, null);
  }
  const aliasedAuthority = new Map(fixture.config.trust);
  const outcomeGrant = aliasedAuthority.get(outcome.issuer);
  aliasedAuthority.set(comparison.issuer, { ...aliasedAuthority.get(comparison.issuer), publicKey: outcomeGrant.publicKey });
  const aliasedComparison = fixture.sign(3, comparison.body, 2);
  assert.equal(evaluateQualifiedMathematicalOutcome({ frontier, outcome, comparison: aliasedComparison },
    { ...fixture.config, trust: aliasedAuthority }).reason, "independent_open_mathematical_comparison_unresolved");
  const incomplete = evaluateQualifiedMathematicalOutcome(fixture.packet("proof", {
    outcome: { after: scope.units.slice(0, 4) },
  }), fixture.config);
  assert.equal(incomplete.reason, "open_outcome_does_not_establish_required_comparison_scope");
  const partial = fixture.cases.partial.scope;
  const relabelled = evaluateQualifiedMathematicalOutcome(fixture.packet("partial", {
    outcome: { statementDigest: partial.statementDigest },
  }), fixture.config);
  assert.equal(relabelled.reason, "open_outcome_does_not_establish_required_comparison_scope");
  const collapsed = evaluateQualifiedMathematicalOutcome(fixture.packet("partial", {
    outcome: { after: partial.units },
  }), fixture.config);
  assert.equal(collapsed.reason, "open_outcome_does_not_establish_required_comparison_scope");
});

test("open registries reject overlapping eligible units and late substitution of baseline, domain or outcome", () => {
  const overlapping = makeQualifiedMathematicalFixture({ openOutcome: true, editRegistry: registry => {
    const [first, second] = registry.scopes;
    second.units = first.units;
    second.before = first.before;
    second.aliases = [];
  } });
  assert.equal(evaluateQualifiedMathematicalOutcome(overlapping.packet("proof"), overlapping.config).reason,
    "invalid_independently_approved_mathematical_configuration");
  const caseSelected = makeQualifiedMathematicalFixture({ openOutcome: true, editRegistry: registry => {
    registry.scopes[0].after = registry.scopes[0].units;
  } });
  assert.equal(evaluateQualifiedMathematicalOutcome(caseSelected.packet("proof"), caseSelected.config).reason,
    "invalid_independently_approved_mathematical_configuration");
  const fixture = makeQualifiedMathematicalFixture({ openOutcome: true });
  const { scope } = fixture.cases.proof;
  for (const [edits, reason] of [
    [{ frontier: { before: [] } }, "frontier_differs_from_precommitted_baseline"],
    [{ frontier: { effectScopeDigest: sha256("new per-recipient domain") } }, "frontier_outside_precommitted_comparison_scope"],
    [{ outcome: { after: [...scope.units, sha256("uncalibrated new dimension")] } }, "noncomparable_or_regressed_scope"],
  ]) {
    assert.equal(evaluateQualifiedMathematicalOutcome(fixture.packet("proof", edits), fixture.config).reason, reason);
  }
  const previouslyScoped = evaluateQualifiedMathematicalOutcome(fixture.packet("lemma", {
    outcome: { statementDigest: fixture.cases.proof.scope.statementDigest },
  }), fixture.config);
  assert.equal(previouslyScoped.reason, "open_statement_reserved_by_another_comparison_scope");
  assert.equal(previouslyScoped.valuation, null);
  const closed = makeQualifiedMathematicalFixture();
  assert.equal(evaluateQualifiedMathematicalOutcome({ ...closed.packet("proof"), comparison: null }, closed.config).reason,
    "invalid_mathematical_outcome_packet");
});
