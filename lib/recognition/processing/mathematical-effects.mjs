import { factDigest, sha256, trustedFact } from "../automated/evaluate.mjs";
import { evaluateQualifiedMathematicalOutcome } from "../implementation/mathematical-valuation.mjs";
import { selectEffectivePolicy, trustedTimedFact } from "../implementation/policy-clock.mjs";
import { digestValue, positive, shape } from "./evidence.mjs";

export const mathematicalPurpose = "mathematical:verified-impact";
const policyId = "lts-mathematical-valuation";
const ruleId = "mathematical-verified-units-v1";
const cutKind = "mathematical-shadow-cut";
const effectId = digest => "mathematical:" + sha256(JSON.stringify(["lts.mathematical-effect.v1", digest]));
const digestWire = shape => sha256(JSON.stringify(shape));
const status = (state, reason, extra = {}) => ({ status: state, reasons: [reason], valuation: null,
  earned: false, issuanceEnabled: false, ...extra });

function distinctAuthorities(receipts, trust) {
  const keys = receipts.map(receipt => trust.get(receipt?.issuer)?.publicKey);
  return keys.every((key, index) => key && keys.slice(0, index).every(previous => previous && !key.equals(previous)));
}

function verifiedBeneficiaries(identity, digest, trust, asOf, amount) {
  if (!trustedTimedFact(identity, "mathematical-identity", trust, asOf)) return null;
  const body = identity.body;
  if (!shape(body, ["decisionDigest", "ownership", "beneficiaries"]) || body.decisionDigest !== digest
      || !Array.isArray(body.beneficiaries) || !body.beneficiaries.length
      || body.beneficiaries.length > Math.min(50, amount)
      || (body.beneficiaries.length === 1 ? body.ownership !== "sole" : body.ownership !== "joint-equal-complete")
      || !body.beneficiaries.every(id => typeof id === "string" && /^github:[1-9][0-9]{0,19}$/.test(id)
        && BigInt(id.slice(7)) <= 18446744073709551615n)
      || new Set(body.beneficiaries).size !== body.beneficiaries.length) return null;
  return [...body.beneficiaries].sort();
}

export function assessMathematicalObservation(evidence, lane, trust, configuration) {
  const scope = evidence?.frontier?.body?.effectScopeDigest;
  const claimedAchievement = evidence?.comparison?.body?.achievementDigest;
  const transition = digestValue(claimedAchievement) ? claimedAchievement : null;
  const hasComparison = evidence && Object.hasOwn(evidence, "comparison");
  const work = digestValue(scope) && typeof evidence.targetId === "string"
    && /^[A-Za-z0-9_][A-Za-z0-9_.:'-]{0,159}$/.test(evidence.targetId)
    ? { workId: effectId(scope), purposeId: mathematicalPurpose, targetId: evidence.targetId } : null;
  const disposition = (state, reason, extra = {}) => ({
    work, result: status(state, reason), authenticated: false, sourceActors: [],
    comparison: null, transition, ...extra,
  });
  const fields = ["targetId", "frontier", "outcome", "clock", "identity", "accounting"];
  if (hasComparison) fields.push("comparison");
  if (!work || !shape(evidence, fields)) {
    return disposition("pending", "exact_mathematical_observation_unresolved");
  }
  if (lane === "historical") return disposition("pending", "historical_rate_free");
  if (!configuration) return disposition("pending", "authorized_mathematical_policy_missing");
  const { schedule, scheduleDigest, asOf, policies } = configuration;
  const { frontier, outcome, clock, identity, accounting, comparison } = evidence;
  const selected = selectEffectivePolicy({ source: outcome, clock }, { schedule, scheduleDigest, trust, asOf });
  const control = policies.get(selected.policyDigest);
  if (selected.status !== "selected" || !control) {
    return disposition("held", selected.reason ?? "effective_mathematical_policy_unresolved");
  }
  const qualified = evaluateQualifiedMathematicalOutcome({ frontier, outcome, ...(hasComparison && { comparison }) }, { ...control,
    policyDigest: selected.policyDigest, trust, asOf });
  const authorities = [control.calibrationApproval, schedule, clock, frontier, outcome, ...(hasComparison ? [comparison] : [])];
  if (qualified.effectId !== work.workId || qualified.targetId !== work.targetId
      || !distinctAuthorities(authorities, trust)) {
    return disposition("held", "approved_mathematical_scope_unresolved");
  }
  const extra = { authenticated: true, comparison: qualified.comparisonDigest ?? null,
    ...(qualified.achievementDigest && { achievementDigest: qualified.achievementDigest }) };
  if (!qualified.valuation) return disposition(qualified.status, qualified.reason, extra);
  const score = qualified.valuation;
  const decisionWire = JSON.stringify({ schema: "lts.mathematical-valuation-decision.v1",
    targetId: work.targetId, workId: work.workId, purposeId: mathematicalPurpose,
    policyDigest: score.policyDigest, policyRevision: score.policyRevision,
    registryDigest: sha256(control.comparisonRegistryBytes), scopeDigest: scope, route: qualified.route,
    ordinal: selected.ordinal, impactUnits: qualified.impactUnits, comparisonDigest: qualified.comparisonDigest,
    selectionDigest: selected.decisionDigest, scoreEvidenceDigest: score.evidenceDigest,
  });
  const decisionDigest = sha256(decisionWire);
  const beneficiaries = verifiedBeneficiaries(identity, decisionDigest, trust, asOf, score.amountMinor);
  if (!beneficiaries || !distinctAuthorities([...authorities, identity], trust)) {
    return disposition("held", "canonical_mathematical_beneficiary_unresolved", extra);
  }

  const identityDigest = factDigest(identity);
  const valuation = { policyId, policyRevision: score.policyRevision, policyDigest: score.policyDigest,
    evidenceDigest: digestWire([decisionDigest, identityDigest]), ruleId, workId: work.workId,
    purposeId: mathematicalPurpose, band: score.band, amountMinor: score.amountMinor,
    allocations: beneficiaries.map((beneficiaryId, index) => ({
      beneficiaryId, entitlementId: digestWire([work.workId, mathematicalPurpose, beneficiaryId]),
      minor: Math.floor(score.amountMinor / beneficiaries.length) + Number(index < score.amountMinor % beneficiaries.length),
    })),
  };
  const resultDigest = digestWire(valuation);
  const receipt = accounting?.body;
  const bound = trustedTimedFact(accounting, "accounting", trust, asOf)
    && distinctAuthorities([...authorities, identity, accounting], trust)
    && shape(receipt, ["workId", "purposeId", "policyDigest", "evidenceDigest", "resultDigest", "scopeDigest", "disposition"])
    && receipt.workId === work.workId && receipt.purposeId === mathematicalPurpose
    && receipt.policyDigest === valuation.policyDigest && receipt.evidenceDigest === valuation.evidenceDigest
    && receipt.resultDigest === resultDigest && digestValue(receipt.scopeDigest);
  const resultFields = { resultDigest, categories: qualified.categories };
  if (bound && receipt.disposition === "equivalent") {
    return disposition("held", "equivalent_prior_recognition", { ...extra, scopeDigest: receipt.scopeDigest,
      sourceActors: beneficiaries, result: status("held", "equivalent_prior_recognition", resultFields) });
  }
  if (!bound || receipt.disposition !== "clear") {
    return disposition("held", "mathematical_accounting_scope_unresolved", { ...extra, sourceActors: beneficiaries,
      result: status("held", "mathematical_accounting_scope_unresolved", resultFields) });
  }
  return disposition("hypothetical", "verified_mathematical_effect_hypothetical_only", {
    ...extra, sourceActors: beneficiaries, scopeDigest: receipt.scopeDigest,
    result: status("hypothetical", "verified_mathematical_effect_hypothetical_only", { ...resultFields, valuation }),
    mathematicalBinding: { decisionWire, decisionDigest, identityDigest, effectiveOrdinal: selected.ordinal, scopeDigest: receipt.scopeDigest,
      accountingIssuer: accounting.issuer, accountingDigest: factDigest(accounting),
      ...(qualified.achievementDigest && { achievementDigest: qualified.achievementDigest }) },
  });
}

export function reviewMathematicalCut(facts, frontier, authority, address) {
  const body = frontier?.body;
  const approved = new Map();
  if (authority && trustedFact(frontier, cutKind, new Map([[authority.issuer, { ...authority, kind: cutKind }]]))
      && shape(body, ["cutDigest", "targetId", "purposeId", "members"])
      && body.cutDigest === address.cutDigest && body.targetId === address.targetId && body.purposeId === mathematicalPurpose
      && Array.isArray(body.members) && body.members.length <= 256
      && body.members.every((row, i) => Array.isArray(row) && row.length === 2
        && /^mathematical:[a-f0-9]{64}$/.test(row[0]) && digestValue(row[1]) && (!i || body.members[i - 1][0] < row[0]))) {
    for (const [work, scope] of body.members) approved.set(work, scope);
  }

  const groups = new Map();
  for (const fact of facts) {
    if (!groups.has(fact.workId)) groups.set(fact.workId, []);
    groups.get(fact.workId).push(fact);
  }
  return [...groups.keys()].sort().map(workId => {
    const rows = groups.get(workId);
    const authenticated = rows.filter(row => row.authenticated);
    const sourceActors = [...new Set(authenticated.flatMap(row => row.sourceActors))].sort();
    const base = { workId, targetId: address.targetId, purposeId: mathematicalPurpose, sourceActors };
    const scope = approved.get(workId);
    if (!scope) return status("held", "mathematical_complete_cut_scope_unresolved", base);
    if (authenticated.some(row => row.achievementConflict)) {
      return status("held", "verified_achievement_has_competing_scopes", base);
    }
    if (authenticated.some(row => row.immutableConflict || row.targetConflict)) {
      return status("held", "immutable_or_mathematical_scope_conflict", base);
    }
    if (authenticated.some(row => row.scopeDigest === scope && row.result.reasons.includes("equivalent_prior_recognition"))) {
      return status("duplicate", "equivalent_prior_recognition", base);
    }
    const ready = authenticated.filter(row => row.mathematicalBinding && row.scopeDigest === scope)
      .sort((left, right) => left.mathematicalBinding.effectiveOrdinal - right.mathematicalBinding.effectiveOrdinal
        || left.result.resultDigest.localeCompare(right.result.resultDigest)
        || left.mathematicalBinding.accountingDigest.localeCompare(right.mathematicalBinding.accountingDigest));
    if (!ready.length) return status("pending", "mathematical_entitlement_unresolved", base);
    const decisionBasis = row => {
      const { evidenceDigest, ...valuation } = row.result.valuation;
      const decision = JSON.parse(row.mathematicalBinding.decisionWire);
      return JSON.stringify([valuation, decision.route, decision.impactUnits, row.comparison]);
    };
    const basis = decisionBasis(ready[0]);
    if (authenticated.length !== ready.length || ready.some(row => decisionBasis(row) !== basis)) {
      return status("held", "conflicting_verified_mathematical_effects", base);
    }
    const winner = ready[0];
    return { ...winner.result, ...base, mathematicalBinding: { ...winner.mathematicalBinding, cutDigest: body.cutDigest,
      frontierDigest: factDigest(frontier) } };
  });
}
