import { sign, verify } from "node:crypto";
import { canonical, digestValue, identifier, shape } from "./evidence.mjs";

const limit = 512;
const mappingFields = ["cutDigest", "targetId", "purposeId", "members"];
const memberFields = ["workId", "canonicalWorkId", "effectId", "resultDigest", "scopeDigest"];
const reviewFields = ["session", "cutDigest", "targetId", "purposeId", "reservation", "issuedAtMs", "expiresAtMs"];
export const validTarget = value => typeof value === "string" && /^[A-Za-z0-9_][A-Za-z0-9_.:'-]{0,159}$/.test(value);
export const cutFactLimit = limit;

function wire(domain, issuer, body, fields) {
  if (!identifier(issuer) || !shape(body, fields)) throw new TypeError("invalid review envelope");
  return Buffer.from(canonical([domain, issuer, body], domain === "effect-mapping.v1" ? 262_144 : 4096));
}

function signer(domain, fields, issuer, body, privateKey) {
  return { issuer, body, signature: sign(null, wire(domain, issuer, body, fields), privateKey).toString("base64") };
}

function authenticated(domain, fields, envelope, authority) {
  if (!authority || !shape(envelope, ["issuer", "body", "signature"]) || envelope.issuer !== authority.issuer
      || typeof envelope.signature !== "string" || !/^[A-Za-z0-9+/]{86}==$/.test(envelope.signature)) return false;
  try {
    return verify(null, wire(domain, envelope.issuer, envelope.body, fields), authority.publicKey,
      Buffer.from(envelope.signature, "base64"));
  } catch {
    return false;
  }
}

export function signReviewPermit(issuer, body, privateKey) {
  return signer("receipt-review.v1", reviewFields, issuer, body, privateKey);
}

export function authorizedReview(permit, authority) {
  return authenticated("receipt-review.v1", reviewFields, permit, authority);
}

export function signEffectMapping(issuer, body, privateKey) {
  return signer("effect-mapping.v1", mappingFields, issuer, body, privateKey);
}

function mappingFor(envelope, authority, address) {
  const body = envelope?.body;
  if (!shape(body, mappingFields) || !Array.isArray(body.members) || !body.members.length || body.members.length > limit
      || ["cutDigest", "targetId", "purposeId"].some(field => body[field] !== address[field])
      || !authenticated("effect-mapping.v1", mappingFields, envelope, authority)) return null;
  const byWork = new Map();
  for (const member of body.members) {
    if (!shape(member, memberFields) || ![member.workId, member.canonicalWorkId, member.effectId].every(identifier)
        || ![member.resultDigest, member.scopeDigest].every(digestValue) || byWork.has(member.workId)) return null;
    byWork.set(member.workId, member);
  }
  return byWork;
}

const order = (a, b) => a < b ? -1 : a > b ? 1 : 0;
const disposition = (status, reasons, data = {}) => ({ status, reasons, valuation: null,
  resultDigest: null, earned: false, issuanceEnabled: false, ...data });

// Diagnostic only. Arbitrary signed mappings can compare receipt grouping, but
// this projection has no evidence-derived semantic binding for accounting.
export function evaluateCut(facts, effects, authority, address) {
  const groups = new Map();
  for (const fact of facts) {
    const group = groups.get(fact.workId) ?? [];
    group.push(fact);
    groups.set(fact.workId, group);
  }
  const mapping = mappingFor(effects, authority, address);
  const valuedGroups = [...groups].filter(([, group]) => group.some(row => row.result.resultDigest));
  const pendingSibling = [...groups.values()].some(group => !group.some(row => row.result.resultDigest)
    && group.some(row => row.authenticated));
  const authorityComplete = mapping && valuedGroups.length === mapping.size && valuedGroups.every(([workId, group]) =>
    group.some(row => row.result.resultDigest === mapping.get(workId)?.resultDigest));
  const byEffect = new Map();
  const byComparison = new Map();
  if (authorityComplete) for (const [workId, member] of mapping) {
    const effect = byEffect.get(member.effectId) ?? new Set();
    effect.add(workId);
    byEffect.set(member.effectId, effect);
    for (const row of groups.get(workId)) {
      if (!row.comparison) continue;
      const assigned = byComparison.get(row.comparison) ?? new Set();
      assigned.add(member.effectId);
      byComparison.set(row.comparison, assigned);
    }
  }
  const split = new Set();
  for (const assigned of byComparison.values()) {
    if (assigned.size > 1) for (const effectId of assigned) split.add(effectId);
  }
  const assessed = [...groups].sort(([left], [right]) => order(left, right)).map(([workId, group]) => {
    const { targetId, purposeId } = address;
    const sourceActors = [...new Set(group.flatMap(row => row.sourceActors))].sort();
    const base = { workId, purposeId, targetId, sourceActors };
    const candidates = group.filter(row => row.result.resultDigest);
    if (group.some(row => row.immutableConflict || row.targetConflict)) {
      return disposition("held", ["immutable_or_work_scope_conflict"], base);
    }
    if (!candidates.length) {
      return disposition("pending", [...new Set(group.flatMap(row => row.result.reasons))].sort(), base);
    }
    const digests = new Set(candidates.map(row => row.result.resultDigest));
    if (digests.size !== 1) return disposition("held", ["conflicting_verified_results"], base);
    const member = authorityComplete ? mapping.get(workId) : null;
    if (!member) return disposition("held", [valuedGroups.length > 1
      ? "target_purpose_overlap_unresolved"
      : "canonical_effect_unverified"], base);
    if (split.has(member.effectId) || pendingSibling) {
      return disposition("held", [split.has(member.effectId) ? "same_comparison_split_across_effects"
        : "pending_effect_overlap_unresolved"], { ...base, effectId: member.effectId });
    }
    if (candidates.some(row => row.scopeDigest && row.scopeDigest !== member.scopeDigest)) {
      return disposition("held", ["conflicting_accounting_scopes"], { ...base, effectId: member.effectId });
    }
    const correctScope = candidates.filter(row => row.scopeDigest === member.scopeDigest &&
      row.result.resultDigest === member.resultDigest);
    const equivalent = correctScope.some(row => row.result.reasons.includes("equivalent_prior_recognition"));
    if (equivalent) return disposition("duplicate", ["equivalent_prior_recognition"], { ...base, effectId: member.effectId });
    const ready = correctScope.filter(row => row.result.status === "hypothetical");
    // Missing facts can be resolved by a complete observation. A signed
    // contrary disposition at the same scope continues to hold the effect.
    if (!ready.length || correctScope.some(row => row.result.status === "held")) {
      return disposition("held", ["accounting_scope_or_clearance_unresolved"], { ...base, effectId: member.effectId });
    }
    // Every value here is bound to the same exact result digest.
    const { valuation, resultDigest } = ready[0].result;
    return disposition("hypothetical", ["verified_effect_hypothetical_only"], {
      ...base, effectId: member.effectId, valuation, resultDigest,
    });
  });
  const results = new Map(assessed.map(row => [row.workId, row]));
  const outcomes = assessed.map(row => {
    const member = authorityComplete ? mapping.get(row.workId) : null;
    if (!member) return row;
    const siblings = [...byEffect.get(member.effectId)];
    const canonical = results.get(member.canonicalWorkId);
    const matching = canonical && siblings.includes(member.canonicalWorkId)
      && siblings.every(workId => mapping.get(workId).canonicalWorkId === member.canonicalWorkId);
    const detail = { workId: row.workId, purposeId: row.purposeId, targetId: row.targetId,
      sourceActors: row.sourceActors, effectId: member.effectId };
    if (row.reasons.includes("immutable_or_work_scope_conflict")) return row;
    if (siblings.some(workId => results.get(workId)?.reasons.includes("equivalent_prior_recognition"))) {
      return disposition("duplicate", ["equivalent_prior_recognition"], detail);
    }
    if (!matching || siblings.some(workId => results.get(workId)?.status !== "hypothetical")) {
      return row.status !== "hypothetical" ? row : disposition("held", ["canonical_alias_unresolved"], detail);
    }
    if (row.workId === member.canonicalWorkId) return row;
    // Aliases can preserve attribution but cannot move the same pool twice.
    const aliasesAgree = (left, right) => left?.ruleId === right?.ruleId && left?.amountMinor === right?.amountMinor
      && left?.band === right?.band && left?.policyDigest === right?.policyDigest
      && canonicalAllocations(left) === canonicalAllocations(right);
    if (!aliasesAgree(row.valuation, canonical.valuation)) return disposition("held", ["canonical_alias_unresolved"], detail);
    return disposition("duplicate", ["same_canonical_effect"], detail);
  });
  const heldEffects = new Set(outcomes.filter(row => row.status === "held").map(row => row.effectId));
  return outcomes.map(row => {
    // An incompatible alias cannot leave the canonical sibling eligible.
    if (row.status !== "hypothetical" || !heldEffects.has(row.effectId)) return row;
    const { workId, purposeId, targetId, sourceActors, effectId } = row;
    return disposition("held", ["canonical_alias_unresolved"], { workId, purposeId, targetId, sourceActors, effectId });
  });
}

function canonicalAllocations(valuation) {
  return JSON.stringify(valuation?.allocations.map(({ beneficiaryId, minor }) => [beneficiaryId, minor]));
}
