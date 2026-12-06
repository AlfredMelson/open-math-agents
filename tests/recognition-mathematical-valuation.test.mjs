import assert from "node:assert/strict";
import { generateKeyPairSync } from "node:crypto";
import test from "node:test";
import { factDigest, sha256, signedFact } from "../lib/recognition/automated/evaluate.mjs";
import { evaluateMathematicalOutcome } from "../lib/recognition/implementation/mathematical-valuation.mjs";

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
