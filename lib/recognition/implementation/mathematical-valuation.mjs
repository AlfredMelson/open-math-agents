import { factDigest, ordinaryBandAmounts, sha256, trustedFact } from "../automated/evaluate.mjs";

const bands = new Map(Object.entries(ordinaryBandAmounts));
const routes = new Map([
  ["complete-proof", { categories: ["A01"], relations: ["proves-exact-claim", "refutes-exact-claim"] }],
  ["partial-result", { categories: ["A03", "A06"], relations: ["establishes-proper-subscope"] }],
  ["reusable-lemma", { categories: ["A04"], relations: ["discharges-verified-obligations"] }],
  ["research-transfer", { categories: ["C02", "C07"], relations: ["independently-discharge-by-verified-transfer"] }],
]);
const contractFields = ["schema", "revision", "domainDigest", "rules", "developmentDigest", "calibrationDigest",
  "holdoutDigest", "adversarialDigest"];
const approvalFields = ["contractDigest", "authorizationDigest", "validationDigest", "activationOrdinal"];
const frontierFields = ["contractDigest", "effectScopeDigest", "statementDigest", "route", "ordinal", "units", "before"];
const outcomeFields = ["frontierDigest", "scopeDigest", "route", "relation", "ordinal", "statementDigest",
  "artifactDigest", "verificationDigest", "transferSourceDigest", "after"];
const kind = { approval: "mathematical-calibration-approval", frontier: "mathematical-effect-frontier",
  outcome: "verified-mathematical-effect" };

const digest = value => typeof value === "string" && /^[a-f0-9]{64}$/.test(value);
const ordinal = value => Number.isSafeInteger(value) && value > 0;
const exact = (object, fields) => object !== null && typeof object === "object" && !Array.isArray(object)
  && Object.keys(object).length === fields.length && fields.every(field => Object.hasOwn(object, field));
const orderedUnits = units => Array.isArray(units) && units.length <= 64 && units.every((value, index) =>
  digest(value) && (!index || units[index - 1] < value));

function readRules(bytes) {
  if (!Buffer.isBuffer(bytes) || bytes.length > 8192) throw new TypeError("Invalid mathematical valuation contract");
  const contract = JSON.parse(bytes.toString("utf8"));
  if (!exact(contract, contractFields) || contract.schema !== "lts.mathematical-valuation.v1"
      || typeof contract.revision !== "string" || !/^[a-z0-9][a-z0-9.-]{0,100}$/.test(contract.revision)
      || !digest(contract.domainDigest) || !Array.isArray(contract.rules) || !contract.rules.length
      || contract.rules.length > routes.size) throw new TypeError("Invalid mathematical valuation contract");
  const cohorts = [contract.developmentDigest, contract.calibrationDigest, contract.holdoutDigest, contract.adversarialDigest];
  if (!cohorts.every(digest) || new Set(cohorts).size !== cohorts.length) {
    throw new TypeError("Independent cohort digests are required");
  }
  const rules = new Map();
  for (const rule of contract.rules) {
    if (!exact(rule, ["route", "thresholds", "exceptionalFrom"]) || !routes.has(rule.route) || rules.has(rule.route)
        || !Array.isArray(rule.thresholds) || !rule.thresholds.length || rule.thresholds.length > bands.size
        || !ordinal(rule.exceptionalFrom) || rule.exceptionalFrom > 65) {
      throw new TypeError("Invalid mathematical valuation route");
    }
    let previousMinimum = 0;
    let previousAmount = 0;
    for (const threshold of rule.thresholds) {
      const amount = bands.get(threshold?.band);
      if (!exact(threshold, ["minimum", "band"]) || !ordinal(threshold.minimum) || threshold.minimum > 64
          || threshold.minimum <= previousMinimum || amount === undefined || amount <= previousAmount
          || threshold.minimum >= rule.exceptionalFrom) {
        throw new TypeError("Mathematical thresholds must be strictly increasing and use ordinary bands");
      }
      previousMinimum = threshold.minimum;
      previousAmount = amount;
    }
    rules.set(rule.route, rule);
  }
  return { contract, rules };
}

function independentlyTyped(receipt, kind, trust, asOf) {
  const grant = typeof receipt?.issuer === "string" ? trust.get(receipt.issuer) : null;
  return grant?.publicKey?.type === "public" && ordinal(grant.validFrom) && ordinal(grant.validThrough)
    && asOf >= grant.validFrom && asOf <= grant.validThrough
    && (grant.revokedAt === null || (ordinal(grant.revokedAt) && asOf < grant.revokedAt))
    && trustedFact(receipt, kind, trust);
}

function independent(receipts, trust) {
  const keys = receipts.map(receipt => trust.get(receipt.issuer).publicKey);
  return keys.every((key, index) => keys.slice(0, index).every(previous => !key.equals(previous)));
}

function result(status, reason, details = {}) {
  return { status, reason, valuation: null, earned: false, issuanceEnabled: false, ...details };
}

/**
 * Evaluate one complete independently scoped effect of a comparable domain.
 * The adopted policy digest and approvals come from the isolated reviewer.
 * Intake has no route into these arguments or an accounting writer.
 */
export function evaluateMathematicalOutcome(
  { frontier, outcome } = {}, { contractBytes, policyDigest, calibrationApproval, trust = new Map(), asOf } = {},
) {
  if (!Buffer.isBuffer(contractBytes) || contractBytes.length > 8192 || !digest(policyDigest)
      || sha256(contractBytes) !== policyDigest) return result("pending", "authorized_mathematical_policy_missing");
  const { contract, rules } = readRules(contractBytes);
  const approval = calibrationApproval?.body;
  if (!ordinal(asOf) || !exact(approval, approvalFields) || approval.contractDigest !== policyDigest
      || !digest(approval.authorizationDigest) || !digest(approval.validationDigest)
      || !ordinal(approval.activationOrdinal) || approval.activationOrdinal > asOf
      || !independentlyTyped(calibrationApproval, kind.approval, trust, asOf)) {
    return result("pending", "independent_calibration_and_holdout_approval_missing");
  }
  const base = frontier?.body;
  if (!exact(base, frontierFields) || base.contractDigest !== policyDigest || !digest(base.effectScopeDigest)
      || !digest(base.statementDigest) || !routes.has(base.route)
      || !ordinal(base.ordinal) || !orderedUnits(base.units) || !base.units.length || !orderedUnits(base.before)
      || !independentlyTyped(frontier, kind.frontier, trust, asOf)) return result("pending", "authenticated_comparable_frontier_missing");
  const effect = outcome?.body;
  if (!exact(effect, outcomeFields) || !independentlyTyped(outcome, kind.outcome, trust, asOf)
      || !independent([calibrationApproval, frontier, outcome], trust)
      || effect.frontierDigest !== factDigest(frontier) || effect.scopeDigest !== base.effectScopeDigest || effect.route !== base.route
      || !ordinal(effect.ordinal) || effect.ordinal <= base.ordinal || effect.ordinal < approval.activationOrdinal
      || effect.ordinal > asOf || ![effect.statementDigest, effect.artifactDigest, effect.verificationDigest].every(digest)
      || !orderedUnits(effect.after)) {
    return result("held", "exact_independently_verified_mathematical_effect_unresolved");
  }
  const route = routes.get(effect.route);
  const rule = rules.get(effect.route);
  if (!route || !rule) return result("pending", "calibrated_rule_missing_for_observed_route");
  const validTransfer = effect.route === "research-transfer"
    ? digest(effect.transferSourceDigest) && effect.transferSourceDigest !== effect.artifactDigest
    : effect.transferSourceDigest === null;
  if (!route.relations.includes(effect.relation) || !validTransfer) {
    return result("held", "verified_relation_does_not_establish_route_outcome");
  }
  const units = new Set(base.units);
  const prior = new Set(base.before);
  const current = new Set(effect.after);
  if (base.before.some(unit => !units.has(unit) || !current.has(unit))
      || effect.after.some(unit => !units.has(unit))) return result("held", "noncomparable_or_regressed_scope");
  const newlyVerifiedUnits = effect.after.filter(unit => !prior.has(unit));
  const effectId = "mathematical:" + sha256(JSON.stringify(["lts.mathematical-effect.v1", base.effectScopeDigest]));
  const details = { effectId, categories: [...route.categories], newlyVerifiedUnits };
  // A complete result establishes every scoped claim in its approved comparison domain.
  if (effect.route === "complete-proof" && (effect.statementDigest !== base.statementDigest || current.size !== units.size)) {
    return result("held", "complete_claim_domain_not_established", details);
  }
  if (effect.route === "partial-result" && (effect.statementDigest === base.statementDigest || current.size === units.size)) {
    return result("held", "proper_partial_scope_not_established", details);
  }
  if (!newlyVerifiedUnits.length) return result("ineligible", "no_new_verified_mathematical_scope", details);
  if (newlyVerifiedUnits.length >= rule.exceptionalFrom) {
    return result("pending", "no_calibrated_exceptional_mathematical_rule", details);
  }
  const threshold = rule.thresholds.findLast(row => newlyVerifiedUnits.length >= row.minimum);
  if (!threshold) return result("below_threshold", "below_calibrated_scope_threshold", details);

  const valuation = {
    policyRevision: contract.revision, policyDigest, effectId,
    band: threshold.band, amountMinor: bands.get(threshold.band),
    evidenceDigest: sha256(JSON.stringify([factDigest(calibrationApproval), factDigest(frontier), factDigest(outcome)])),
  };
  return result("hypothetical", "calibrated_new_verified_mathematical_scope", { ...details, valuation });
}
