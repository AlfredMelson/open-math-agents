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
const scopeFields = ["anchorDigest", "targetId", "statementDigest", "equivalentStatements", "route", "units", "before", "after", "aliases"];
const openScopeFields = scopeFields.filter(field => field !== "after");
const comparisonFields = ["outcomeDigest", "scopeDigest", "achievementDigest", "after"];
const openContractSchema = "lts.mathematical-valuation.v3";
const outcomeFields = ["frontierDigest", "scopeDigest", "route", "relation", "ordinal", "statementDigest",
  "artifactDigest", "verificationDigest", "transferSourceDigest", "after"];
const kind = { approval: "mathematical-calibration-approval", frontier: "mathematical-effect-frontier",
  outcome: "verified-mathematical-effect", comparison: "mathematical-open-comparison" };

const digest = value => typeof value === "string" && /^[a-f0-9]{64}$/.test(value);
const ordinal = value => Number.isSafeInteger(value) && value > 0;
const exact = (object, fields) => object !== null && typeof object === "object" && !Array.isArray(object)
  && Object.keys(object).length === fields.length && fields.every(field => Object.hasOwn(object, field));
const orderedUnits = units => Array.isArray(units) && units.length <= 64 && units.every((value, index) =>
  digest(value) && (!index || units[index - 1] < value));

const sameUnits = (left, right) => left.length === right.length && left.every((value, index) => value === right[index]);
const includesUnits = (units, subset) => subset.every(unit => units.includes(unit));
const evidenceUnits = units => Array.isArray(units) && units.length <= 64 && units.every(digest);

export const mathematicalScopeDigest = anchorDigest =>
  sha256(JSON.stringify(["lts.mathematical-registered-scope.v1", anchorDigest]));

function readRules(bytes, qualified) {
  if (!Buffer.isBuffer(bytes) || bytes.length > 8192) throw new TypeError("Invalid mathematical valuation contract");
  const contract = JSON.parse(bytes.toString("utf8"));
  const open = qualified && contract?.schema === openContractSchema;
  const schema = open ? openContractSchema : qualified ? "lts.mathematical-valuation.v2" : "lts.mathematical-valuation.v1";
  if (!exact(contract, contractFields) || contract.schema !== schema
      || typeof contract.revision !== "string" || !/^[a-z0-9][a-z0-9.-]{0,100}$/.test(contract.revision)
      || !digest(contract.domainDigest) || !Array.isArray(contract.rules) || !contract.rules.length
      || contract.rules.length > routes.size) throw new TypeError("Invalid mathematical valuation contract");
  const cohorts = [contract.developmentDigest, contract.calibrationDigest, contract.holdoutDigest, contract.adversarialDigest];
  if (!cohorts.every(digest) || new Set(cohorts).size !== cohorts.length) {
    throw new TypeError("Independent cohort digests are required");
  }
  const rules = new Map();
  for (const rule of contract.rules) {
    const fields = ["route", "thresholds", "exceptionalFrom"];
    const exceptionalRate = rule?.exceptionalRateMinor;
    if (qualified && exceptionalRate !== undefined) fields.push("exceptionalRateMinor");
    if (!exact(rule, fields) || (exceptionalRate != null && !ordinal(exceptionalRate))
        || !routes.has(rule.route) || rules.has(rule.route)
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
  return { contract, rules, open };
}

function readComparisonRegistry(bytes, open) {
  const registry = JSON.parse(bytes.toString("utf8"));
  const schema = open ? "lts.mathematical-comparison-registry.v2" : "lts.mathematical-comparison-registry.v1";
  if (!exact(registry, ["schema", "registeredOrdinal", "scopes"]) || registry.schema !== schema
      || !ordinal(registry.registeredOrdinal) || !Array.isArray(registry.scopes) || !registry.scopes.length
      || registry.scopes.length > 32) throw new TypeError("Invalid mathematical comparison registry");
  const scopes = new Map();
  const canonicalUnits = new Set();
  const awardedUnits = new Set();
  const statementScopes = new Map();
  const globalAliases = new Map();
  for (const scope of registry.scopes) {
    if (!exact(scope, open ? openScopeFields : scopeFields) || !digest(scope.anchorDigest) || !digest(scope.statementDigest)
        || typeof scope.targetId !== "string" || !/^[A-Za-z0-9_][A-Za-z0-9_.:'-]{0,159}$/.test(scope.targetId)
        || !routes.has(scope.route) || !orderedUnits(scope.units) || !scope.units.length
        || !orderedUnits(scope.before) || !orderedUnits(scope.equivalentStatements)
        || scope.equivalentStatements.includes(scope.statementDigest)
        || !Array.isArray(scope.aliases) || scope.aliases.length > 64) {
      throw new TypeError("Invalid mathematical comparison scope");
    }
    const attainable = open ? scope.units : scope.after;
    if (!orderedUnits(attainable) || !includesUnits(scope.units, attainable) || !includesUnits(attainable, scope.before)
        || scope.before.length === attainable.length
        || (!open && scope.route === "complete-proof" && !sameUnits(scope.units, attainable))
        || (scope.route === "partial-result" && (open ? scope.before.length + 1 >= scope.units.length
          : sameUnits(scope.units, attainable) || !scope.equivalentStatements.length))) {
      throw new TypeError("Invalid mathematical comparison scope");
    }
    const scopeDigest = mathematicalScopeDigest(scope.anchorDigest);
    if (scopes.has(scopeDigest)) throw new TypeError("Repeated mathematical comparison anchor");
    const statements = scope.route === "partial-result" ? scope.equivalentStatements : [scope.statementDigest, ...scope.equivalentStatements];
    // An open scope reserves every possible newly verified unit, including ones no current claim establishes.
    const potentiallyAwardedUnits = attainable.filter(unit => !scope.before.includes(unit));
    if (potentiallyAwardedUnits.some(unit => awardedUnits.has(unit)) || statements.some(statement => statementScopes.has(statement))) {
      throw new TypeError("Mathematical comparison scopes overlap on newly recognized achievement");
    }
    for (const unit of scope.units) canonicalUnits.add(unit);
    for (const unit of potentiallyAwardedUnits) awardedUnits.add(unit);
    for (const statement of statements) statementScopes.set(statement, scopeDigest);
    const aliases = new Map();
    for (const alias of scope.aliases) {
      if (!exact(alias, ["digest", "units"]) || !digest(alias.digest) || !orderedUnits(alias.units)
          || !alias.units.length || !includesUnits(scope.units, alias.units) || aliases.has(alias.digest)
          || (globalAliases.has(alias.digest) && !sameUnits(globalAliases.get(alias.digest), alias.units))) {
        throw new TypeError("Ambiguous mathematical comparison alias");
      }
      aliases.set(alias.digest, alias.units);
      globalAliases.set(alias.digest, alias.units);
    }
    scopes.set(scopeDigest, { ...scope, statements, aliases });
  }
  if ([...globalAliases.keys()].some(alias => canonicalUnits.has(alias))) {
    throw new TypeError("A mathematical alias cannot replace a canonical unit");
  }
  return { registeredOrdinal: registry.registeredOrdinal, scopes, statementScopes };
}

function normalizeUnits(digests, scope) {
  const units = new Set();
  for (const digest of digests) {
    if (scope.units.includes(digest)) units.add(digest);
    else if (scope.aliases.has(digest)) {
      for (const unit of scope.aliases.get(digest)) units.add(unit);
    } else return null;
  }
  return [...units].sort();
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
export function evaluateMathematicalOutcome(packet, config) {
  return evaluate(packet, config, false);
}

export function evaluateQualifiedMathematicalOutcome(packet, config) {
  if (!exact(packet, ["frontier", "outcome"]) && !exact(packet, ["frontier", "outcome", "comparison"])) {
    return result("held", "invalid_mathematical_outcome_packet");
  }
  try {
    return evaluate(packet, config, true);
  } catch (error) {
    if (!(error instanceof TypeError || error instanceof SyntaxError)) throw error;
    return result("held", "invalid_independently_approved_mathematical_configuration");
  }
}

function evaluate(
  packet = {}, { contractBytes, policyDigest, calibrationApproval, comparisonRegistryBytes,
    trust = new Map(), asOf } = {}, qualified,
) {
  if (!Buffer.isBuffer(contractBytes) || contractBytes.length > 8192 || !digest(policyDigest)
      || sha256(contractBytes) !== policyDigest) return result("pending", "authorized_mathematical_policy_missing");
  const { frontier, outcome, comparison } = packet;
  const { contract, rules, open } = readRules(contractBytes, qualified);
  if (qualified && !open && Object.hasOwn(packet, "comparison")) {
    return result("held", "invalid_mathematical_outcome_packet");
  }
  const approval = calibrationApproval?.body;
  if (!ordinal(asOf) || !exact(approval, approvalFields) || approval.contractDigest !== policyDigest
      || !digest(approval.authorizationDigest) || !digest(approval.validationDigest)
      || !ordinal(approval.activationOrdinal) || approval.activationOrdinal > asOf
      || !independentlyTyped(calibrationApproval, kind.approval, trust, asOf)) {
    return result("pending", "independent_calibration_and_holdout_approval_missing");
  }
  let registry;
  if (qualified) {
    if (!Buffer.isBuffer(comparisonRegistryBytes) || comparisonRegistryBytes.length > 262_144
        || sha256(comparisonRegistryBytes) !== contract.domainDigest) {
      return result("pending", "independently_approved_comparison_registry_missing");
    }
    registry = readComparisonRegistry(comparisonRegistryBytes, open);
    if (registry.registeredOrdinal >= approval.activationOrdinal) {
      return result("held", "comparison_scope_not_precommitted_before_activation");
    }
  }
  const base = frontier?.body;
  const validEvidenceUnits = qualified ? evidenceUnits : orderedUnits;
  if (!exact(base, frontierFields) || base.contractDigest !== policyDigest || !digest(base.effectScopeDigest)
      || !digest(base.statementDigest) || !routes.has(base.route)
      || !ordinal(base.ordinal) || !orderedUnits(base.units) || !base.units.length || !validEvidenceUnits(base.before)
      || !independentlyTyped(frontier, kind.frontier, trust, asOf)) return result("pending", "authenticated_comparable_frontier_missing");
  const scope = registry?.scopes.get(base.effectScopeDigest);
  if (qualified && (!scope || scope.route !== base.route || scope.statementDigest !== base.statementDigest
      || registry.registeredOrdinal !== base.ordinal || !sameUnits(scope.units, base.units))) {
    return result("held", "frontier_outside_precommitted_comparison_scope");
  }
  const scopedPrior = qualified ? normalizeUnits(base.before, scope) : base.before;
  if (qualified && (!scopedPrior || !sameUnits(scope.before, scopedPrior))) {
    return result("held", "frontier_differs_from_precommitted_baseline");
  }
  const effect = outcome?.body;
  if (!exact(effect, outcomeFields) || !independentlyTyped(outcome, kind.outcome, trust, asOf)
      || !independent([calibrationApproval, frontier, outcome], trust)
      || effect.frontierDigest !== factDigest(frontier) || effect.scopeDigest !== base.effectScopeDigest || effect.route !== base.route
      || !ordinal(effect.ordinal) || effect.ordinal <= base.ordinal || effect.ordinal < approval.activationOrdinal
      || effect.ordinal > asOf || ![effect.statementDigest, effect.artifactDigest, effect.verificationDigest].every(digest)
      || !validEvidenceUnits(effect.after)) {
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

  const scopedCurrent = qualified ? normalizeUnits(effect.after, scope) : effect.after;
  if (!scopedCurrent || !includesUnits(base.units, scopedCurrent) || !includesUnits(scopedCurrent, scopedPrior)) {
    return result("held", "noncomparable_or_regressed_scope");
  }
  const independentComparison = comparison?.body;
  if (open && (!exact(independentComparison, comparisonFields)
      || !independentlyTyped(comparison, kind.comparison, trust, asOf)
      || !independent([calibrationApproval, frontier, outcome, comparison], trust)
      || independentComparison.outcomeDigest !== factDigest(outcome)
      || independentComparison.scopeDigest !== base.effectScopeDigest
      || !digest(independentComparison.achievementDigest) || !orderedUnits(independentComparison.after)
      || !sameUnits(independentComparison.after, scopedCurrent))) {
    return result("held", "independent_open_mathematical_comparison_unresolved");
  }
  const newlyVerifiedUnits = scopedCurrent.filter(unit => !scopedPrior.includes(unit));
  const effectId = "mathematical:" + sha256(JSON.stringify(["lts.mathematical-effect.v1", base.effectScopeDigest]));
  const details = { effectId, categories: [...route.categories], newlyVerifiedUnits };
  if (qualified) {
    Object.assign(details, {
      targetId: scope.targetId,
      scopeAnchorDigest: scope.anchorDigest,
      scopeDigest: base.effectScopeDigest,
      route: effect.route,
      relation: effect.relation,
      comparisonDigest: sha256(JSON.stringify(["lts.mathematical-normalized-comparison.v1",
        base.effectScopeDigest, effect.route, effect.relation, scopedPrior, scopedCurrent,
        ...(open ? [independentComparison.achievementDigest] : [])])),
      impactUnits: newlyVerifiedUnits.length,
    });
    if (open) {
      details.achievementDigest = independentComparison.achievementDigest;
      const registeredScope = registry.statementScopes.get(effect.statementDigest);
      if (registeredScope && registeredScope !== base.effectScopeDigest) {
        return result("held", "open_statement_reserved_by_another_comparison_scope", details);
      }
    }
    if (!open && !scope.statements.includes(effect.statementDigest)) {
      return result("held", "statement_representation_outside_precommitted_scope", details);
    }
    if (!newlyVerifiedUnits.length) return result("ineligible", "no_new_verified_mathematical_scope", details);
    if (open && ((scope.route === "complete-proof" && !sameUnits(scope.units, scopedCurrent))
        || (scope.route === "partial-result" && (sameUnits(scope.units, scopedCurrent)
          || effect.statementDigest === scope.statementDigest)))) {
      return result("held", "open_outcome_does_not_establish_required_comparison_scope", details);
    }
    if (!open && !sameUnits(scope.after, scopedCurrent)) {
      return result("held", "precommitted_mathematical_achievement_not_established", details);
    }
  } else {
    if (effect.route === "complete-proof" && (effect.statementDigest !== base.statementDigest || scopedCurrent.length !== base.units.length)) {
      return result("held", "complete_claim_domain_not_established", details);
    }
    if (effect.route === "partial-result" && (effect.statementDigest === base.statementDigest || scopedCurrent.length === base.units.length)) {
      return result("held", "proper_partial_scope_not_established", details);
    }
    if (!newlyVerifiedUnits.length) return result("ineligible", "no_new_verified_mathematical_scope", details);
  }

  let band;
  let amountMinor;
  if (newlyVerifiedUnits.length >= rule.exceptionalFrom) {
    if (!qualified || rule.exceptionalRateMinor == null) {
      return result("pending", "no_calibrated_exceptional_mathematical_rule", details);
    }
    const derivedAmount = BigInt(bands.get("major"))
      + BigInt(newlyVerifiedUnits.length - rule.exceptionalFrom + 1) * BigInt(rule.exceptionalRateMinor);
    if (derivedAmount > BigInt(Number.MAX_SAFE_INTEGER)) {
      return result("held", "exceptional_mathematical_amount_exceeds_exact_range", details);
    }
    band = "exceptional";
    amountMinor = Number(derivedAmount);
  } else {
    const threshold = rule.thresholds.findLast(row => newlyVerifiedUnits.length >= row.minimum);
    if (!threshold) return result("below_threshold", "below_calibrated_scope_threshold", details);
    band = threshold.band;
    amountMinor = bands.get(band);
  }

  const valuation = {
    policyRevision: contract.revision, policyDigest, effectId,
    band, amountMinor,
    evidenceDigest: sha256(JSON.stringify([factDigest(calibrationApproval), factDigest(frontier), factDigest(outcome),
      ...(open ? [factDigest(comparison)] : [])])),
  };
  return result("hypothetical", "calibrated_new_verified_mathematical_scope", { ...details, valuation });
}
