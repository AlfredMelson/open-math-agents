import { sign, verify } from "node:crypto";
import { sha256 } from "../automated/evaluate.mjs";
import { canonical, digestValue, identifier, shape } from "./evidence.mjs";

const domain = "lts.e02-release-frontier.v1";
const purpose = "e02:checking-efficiency";
const contextFields = ["workloadSha256", "toolchainSha256", "protocolSha256"];
const fields = ["baselineArtifactSha256", "candidateArtifactSha256", ...contextFields];
const frontierFields = ["cutDigest", "targetId", "purposeId", ...contextFields, "releases", "accountingScopes"];
const maxReleases = 513;
const order = (left, right) => left < right ? -1 : left > right ? 1 : 0;

export function canonicalE02WorkId(source) {
  if (!shape(source, fields) || !fields.every(field => digestValue(source[field]))
      || source.baselineArtifactSha256 === source.candidateArtifactSha256) return null;
  return "e02:" + sha256("lts.e02-effect.v1\n" + fields.map(field => source[field]).join("\n"));
}

export function frontierWire(issuer, body) {
  if (!identifier(issuer) || !shape(body, frontierFields)) throw new TypeError("invalid E02 release frontier envelope");
  return Buffer.from(canonical([domain, issuer, body], 98_304));
}

export function signE02ReleaseFrontier(issuer, body, privateKey) {
  return { issuer, body, signature: sign(null, frontierWire(issuer, body), privateKey).toString("base64") };
}

function verifiedFrontier(envelope, authority, address) {
  if (!authority || !shape(envelope, ["issuer", "body", "signature"]) || envelope.issuer !== authority.issuer
      || authority.publicKey?.type !== "public" || authority.publicKey.asymmetricKeyType !== "ed25519"
      || typeof envelope.signature !== "string" || !/^[A-Za-z0-9+/]{86}==$/.test(envelope.signature)) return null;
  try {
    const wire = frontierWire(envelope.issuer, envelope.body);
    if (!verify(null, wire, authority.publicKey, Buffer.from(envelope.signature, "base64"))) return null;
    const [, , body] = JSON.parse(wire);
    const { cutDigest, targetId, purposeId, workloadSha256, toolchainSha256, protocolSha256, releases, accountingScopes } = body;
    if (!digestValue(cutDigest) || cutDigest !== address.cutDigest || targetId !== address.targetId
        || purposeId !== purpose || purposeId !== address.purposeId
        || ![workloadSha256, toolchainSha256, protocolSha256].every(digestValue)
        || !Array.isArray(releases) || releases.length < 2 || releases.length > maxReleases
        || !releases.every(digestValue) || new Set(releases).size !== releases.length
        || !Array.isArray(accountingScopes) || accountingScopes.length !== releases.length - 1
        || !accountingScopes.every(digestValue)) return null;
    const frontierDigest = sha256(wire);
    const edges = accountingScopes.map((scopeDigest, index) => {
      const comparisonSource = { baselineArtifactSha256: releases[index], candidateArtifactSha256: releases[index + 1],
        workloadSha256, toolchainSha256, protocolSha256 };
      const canonicalWorkId = canonicalE02WorkId(comparisonSource);
      return { canonicalWorkId, comparisonSource, scopeDigest, frontierDigest };
    });
    return { edges, byEffect: new Map(edges.map(edge => [edge.canonicalWorkId, edge])),
      releasePosition: new Map(releases.map((artifact, index) => [artifact, index])) };
  } catch {
    return null;
  }
}

const unique = values => [...new Set(values)].sort();
const hasResult = fact => digestValue(fact.result.resultDigest);
const reasons = facts => unique(facts.flatMap(fact => fact.result.reasons));
const sourceActors = facts => unique(facts.flatMap(fact => fact.sourceActors));
const conflicted = fact => fact.immutableConflict || fact.targetConflict;
const disposition = (status, why, data) => ({ status, reasons: why, valuation: null,
  resultDigest: null, earned: false, issuanceEnabled: false, ...data });

function authenticValuation(fact, expectedWorkId) {
  const { valuation, resultDigest } = fact.result;
  return valuation && valuation.workId === expectedWorkId && valuation.purposeId === purpose
    && valuation.ruleId === "E02-matched-cpu-v1" && Array.isArray(valuation.allocations)
    && sha256(JSON.stringify(valuation)) === resultDigest;
}

function allocationBasis(valuation) {
  return canonical([valuation.policyDigest, valuation.ruleId, valuation.band, valuation.amountMinor,
    valuation.allocations.map(({ beneficiaryId, minor }) => [beneficiaryId, minor])]);
}

function cutDisposition(facts, binding) {
  const canonicalFacts = facts.filter(fact => fact.workId === binding.canonicalWorkId);
  const valued = canonicalFacts.filter(hasResult);
  const exactScope = facts.filter(fact => fact.scopeDigest === binding.scopeDigest && hasResult(fact));
  if (facts.some(conflicted)) return ["held", ["immutable_or_work_scope_conflict"]];
  if (exactScope.some(fact => fact.result.reasons.includes("equivalent_prior_recognition"))) {
    return ["duplicate", ["equivalent_prior_recognition"]];
  }
  if (new Set(facts.map(fact => canonical(unique(fact.sourceActors)))).size > 1) {
    return ["held", ["conflicting_source_ownership_for_effect"]];
  }
  if (facts.some(hasResult) && facts.some(fact => fact.result.status === "below_shadow_threshold"
      || fact.result.reasons.includes("no_automated_exceptional_rule"))) return ["held", ["conflicting_verified_results"]];
  if (facts.some(fact => fact.scopeDigest && fact.scopeDigest !== binding.scopeDigest)) {
    return ["held", ["conflicting_accounting_scopes"]];
  }
  const exactCanonical = exactScope.filter(fact => fact.workId === binding.canonicalWorkId);
  if (!exactCanonical.length) {
    if (valued.length) return ["held", ["accounting_scope_or_clearance_unresolved"]];
    if (facts.some(hasResult)) return ["held", ["canonical_work_evaluation_required"]];
    return ["pending", reasons(facts)];
  }
  if (valued.some(fact => !authenticValuation(fact, binding.canonicalWorkId))
      || new Set(valued.map(fact => allocationBasis(fact.result.valuation))).size !== 1) {
    return ["held", ["conflicting_verified_results"]];
  }
  if (exactScope.some(fact => fact.result.status === "held")) {
    return ["held", ["accounting_scope_or_clearance_unresolved"]];
  }
  // Multiple receipts can support the same decision. Select evidence
  // deterministically after comparing the actual entitlement and amount.
  const ready = exactCanonical.filter(fact => fact.result.status === "hypothetical"
    && fact.result.reasons.includes("ready_for_authorized_local_shadow_writer"))
    .sort((left, right) => order(left.result.resultDigest, right.result.resultDigest))[0];
  if (ready && !ready.result.valuation.allocations.every(({ beneficiaryId }) =>
    /^github:[1-9][0-9]{0,19}$/.test(beneficiaryId) && BigInt(beneficiaryId.slice(7)) <= 18446744073709551615n)) {
    return ["held", ["canonical_beneficiary_identity_unresolved"]];
  }
  if (!ready) return ["held", ["canonical_work_evaluation_required"]];
  const basis = allocationBasis(ready.result.valuation);
  if (facts.some(fact => fact.workId !== binding.canonicalWorkId && authenticValuation(fact, fact.workId)
      && allocationBasis(fact.result.valuation) !== basis)) return ["held", ["conflicting_effect_valuations_or_allocations"]];
  return ["hypothetical", ["verified_effect_hypothetical_only"], ready.result];
}

// A strict cut has no signer-supplied work map. Authenticated benchmark facts
// and the independently certified adjacent release transition determine identity.
export function evaluateSemanticCut(facts, frontier, authority, address) {
  if (!Array.isArray(facts) || facts.length >= maxReleases) throw new RangeError("E02 semantic cut exceeds fact budget");
  const confirmed = verifiedFrontier(frontier, authority, address);
  const effects = new Map(), unresolved = new Map();
  const differentContexts = new Set();
  // Difference counts bound the work for many overlapping nonadjacent spans.
  const priorRanges = new Int16Array((confirmed?.edges.length ?? 0) + 1);
  for (const fact of facts) {
    const effectId = fact.authenticated ? canonicalE02WorkId(fact.comparisonSource) : null;
    if (effectId && confirmed?.byEffect.has(effectId)) {
      const group = effects.get(effectId) ?? new Map();
      const observations = group.get(fact.workId) ?? [];
      observations.push(fact);
      group.set(fact.workId, observations);
      effects.set(effectId, group);
    } else {
      const key = canonical([fact.workId, effectId]);
      const group = unresolved.get(key) ?? { workId: fact.workId, effectId, facts: [], blockers: new Set() };
      group.facts.push(fact);
      if (effectId && confirmed) {
        const comparison = fact.comparisonSource;
        const start = confirmed.releasePosition.get(comparison.baselineArtifactSha256);
        const end = confirmed.releasePosition.get(comparison.candidateArtifactSha256);
        if (end === start + 1) {
          differentContexts.add(confirmed.edges[start].canonicalWorkId);
          group.blockers.add("release_transition_measurement_context_unresolved");
        } else if (end > start + 1 && contextFields.every(field => comparison[field] === confirmed.edges[start].comparisonSource[field])
            && hasResult(fact) && digestValue(fact.scopeDigest) && fact.result.reasons.includes("equivalent_prior_recognition")) {
          priorRanges[start]++;
          priorRanges[end]--;
          group.blockers.add("previous_nonadjacent_credit_overlap_unresolved");
        }
      }
      unresolved.set(key, group);
    }
  }
  const priorOverlap = new Set();
  let coveringPrior = 0;
  confirmed?.edges.forEach((edge, index) => {
    coveringPrior += priorRanges[index];
    if (coveringPrior > 0) priorOverlap.add(edge.canonicalWorkId);
  });
  const { targetId, purposeId } = address;
  const outcomes = [...unresolved.values()].map(({ workId, effectId, facts: group, blockers }) => {
    const base = { workId, targetId, purposeId, sourceActors: sourceActors(group),
      ...(effectId ? { comparisonWorkId: effectId } : {}) };
    if (group.some(conflicted)) return disposition("held", ["immutable_or_work_scope_conflict"], base);
    if (!group.some(hasResult) && !effectId) return disposition("pending", reasons(group), base);
    return disposition("held", blockers.size ? unique(blockers)
      : [confirmed ? "comparable_release_transition_unresolved" : "authenticated_release_frontier_unresolved"], base);
  });
  for (const [effectId, group] of effects) {
    const binding = confirmed.byEffect.get(effectId);
    const allFacts = [...group.values()].flat();
    const [status, why, ready] = cutDisposition(allFacts, binding);
    const blockers = [];
    if (differentContexts.has(effectId)) blockers.push("release_transition_measurement_context_unresolved");
    if (priorOverlap.has(effectId)) blockers.push("previous_nonadjacent_credit_overlap_unresolved");
    for (const [workId, observations] of group) {
      const base = { workId, targetId, purposeId, effectId, sourceActors: sourceActors(observations) };
      if (ready && blockers.length) {
        outcomes.push(disposition("held", blockers, base));
      } else if (ready && workId !== binding.canonicalWorkId) {
        outcomes.push(disposition("duplicate", ["same_canonical_effect"], base));
      } else if (ready) {
        outcomes.push(disposition(status, why, { ...base, valuation: ready.valuation,
          resultDigest: ready.resultDigest, semanticBinding: binding }));
      } else {
        outcomes.push(disposition(status, why, base));
      }
    }
  }
  return outcomes.sort((a, b) => order(a.workId, b.workId)
    || order(a.effectId ?? a.comparisonWorkId ?? "", b.effectId ?? b.comparisonWorkId ?? ""));
}
