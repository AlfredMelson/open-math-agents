import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

const sha = value => createHash("sha256").update(value).digest("hex");
const bytes = readFileSync(new URL("./transfer-policy.json", import.meta.url));
const policy = JSON.parse(bytes);
const seal = JSON.parse(readFileSync(new URL("./transfer-policy.seal.json", import.meta.url)));
const parent = readFileSync(new URL("../remediation/policy.json", import.meta.url));
const rule = policy.amendment;
export const transferPolicy = Object.freeze({ policyRevision: policy.policyRevision, policyDigest: sha(bytes), ruleId: rule.ruleId });
if (transferPolicy.policyDigest !== seal.sha256 || transferPolicy.policyRevision !== seal.revision
    || policy.predecessorPolicyDigest !== sha(parent) || policy.issuanceEnabled !== false
    || policy.historicalSettlement !== false || rule.valuationRule !== null || rule.beneficiaryRule !== null) {
  throw new Error("Unsealed transfer policy or unexpected issuance capability");
}

const hash = value => typeof value === "string" && /^[a-f0-9]{64}$/.test(value);
const id = value => typeof value === "string" && /^[a-z0-9][a-z0-9_.:-]{0,159}$/.test(value);
const actor = value => typeof value === "string" && /^github:[1-9][0-9]{0,19}$/.test(value);
const time = value => typeof value === "string" && Number.isFinite(Date.parse(value)) ? Date.parse(value) : NaN;
const shape = (object, fields) => object !== null && typeof object === "object" && !Array.isArray(object)
  && Object.keys(object).length === fields.length && fields.every(field => Object.hasOwn(object, field));

// Fixtures exercise the decision contract. Only locally pinned, deterministic protocol adapters supply
// the link in real replay. A contributor's free-text self-assessment is never a link receipt.
const linkFields = ["protocol", "repositoryId", "target", "effect", "originDigest", "useDigest", "attributedActor",
  "originIsAncestorOfSubmittedUse", "attribution", "implementation", "scope"];
const reviewFields = ["originPriority", "independence", "historicalOverlap", "conflictEvidenceDigest"];
const priorityStates = ["no_conflict_observed", "copied", "unresolved"];
const independenceStates = ["different_source_actors", "reciprocal", "rediscovered", "unresolved"];
const overlapStates = ["unknown", "equivalent", "no_observed_equivalent"];
const protocols = new Set(["localized-quotient-remainder-v1"]);

function reviewIsBound(review) {
  if (!shape(review, reviewFields) || !priorityStates.includes(review.originPriority)
      || !independenceStates.includes(review.independence) || !overlapStates.includes(review.historicalOverlap)) return false;
  const adverse = review.originPriority === "copied" || ["reciprocal", "rediscovered"].includes(review.independence)
    || review.historicalOverlap === "equivalent";
  return adverse ? hash(review.conflictEvidenceDigest) : review.conflictEvidenceDigest === null;
}

function sourceRole(actorRecord) {
  return actorRecord?.roles?.submitter?.providerAccountId;
}

function acceptedPublication(record) {
  return record?.publication?.status === "verified" && hash(record?.artifact?.sha256) && actor(sourceRole(record));
}

export function evaluateTransfer(input) {
  const decision = (status, reasons, data = {}) => ({ ...transferPolicy,
    status, reasons, earned: false, issuanceEnabled: false, valuation: null, beneficiary: null, ...data });
  if (!shape(input, ["origin", "use", "link", "review"])) {
    return decision("denied", ["unexpected_input_or_manual_override"]);
  }
  const { origin, use, link, review } = input;
  if (!acceptedPublication(origin) || !acceptedPublication(use)) return decision("pending", ["exact_publications_or_actor_bindings_missing"]);
  const originActor = sourceRole(origin);
  const useActor = sourceRole(use);
  if (originActor === useActor) return decision("held", ["same_stable_source_actor"]);
  if (origin.artifact.sha256 === use.artifact.sha256) return decision("held", ["same_artifact_as_original"]);
  if (use.verification?.status !== "accepted" || use.verification.polarity !== "proof") return decision("pending", ["existing_exact_accepted_verification_missing"]);
  if (!shape(link, linkFields) || !protocols.has(link.protocol) || !Number.isSafeInteger(link.repositoryId)
      || link.repositoryId <= 0 || link.repositoryId !== origin.repository?.id || link.repositoryId !== use.repository?.id
      || !id(link.target) || !hash(link.effect) || link.originDigest !== origin.artifact.sha256
      || link.useDigest !== use.artifact.sha256 || link.target !== use.verification.problem) {
    return decision("pending", ["exact_semantic_link_not_available"]);
  }
  if (link.attributedActor !== originActor) return decision("held", ["attributed_actor_does_not_match_exact_origin"]);
  // Chronology is admission (submission) time, never merge or check time: an origin that was checked or merged
  // later must not lose a transfer it was submitted early enough to provide.
  const [originFrom, originThrough, useFrom] = [time(origin.publication.admittedFrom), time(origin.publication.admittedThrough),
    time(use.publication.admittedFrom)];
  if (![originFrom, originThrough, useFrom, time(use.publication.admittedThrough)].every(Number.isFinite) || originFrom > originThrough
      || useFrom > time(use.publication.admittedThrough)) {
    return decision("pending", ["admission_intervals_missing"]);
  }
  if (!link.originIsAncestorOfSubmittedUse || !(originThrough < useFrom)) {
    return decision("held", ["original_work_not_proven_to_precede_downstream_submission"]);
  }
  if (link.attribution !== "explicit-bound-origin" || link.implementation !== "corroborated-in-accepted-derivation"
      || link.scope !== "verified-local-proof-construction") {
    return decision("pending", ["citation_or_implementation_does_not_establish_actual_mathematical_use"]);
  }
  if (!reviewIsBound(review)) return decision("pending", ["provenance_or_overlap_context_not_bound"]);

  // Effect is a protocol-derived semantic key, independent of route label, exact contributor, and retelling.
  // The target key holds ambiguous colliding bases for reconciliation rather than silently multiplying them.
  const workId = "transfer:" + sha(JSON.stringify([link.repositoryId, link.effect]));
  const targetScopeId = "transfer-target:" + sha(JSON.stringify([link.repositoryId, link.target]));
  const context = { workId, targetScopeId, purpose: rule.purpose, sourceActor: originActor, downstreamActor: useActor,
    accounting: review.historicalOverlap, entitlement: "unresolved" };
  if (review.originPriority === "copied") return decision("held", ["earlier_equivalent_origin_disputes_priority"], context);
  if (review.independence === "rediscovered") return decision("held", ["prior_independent_implementation_disputes_transfer"], context);
  if (review.independence === "reciprocal") return decision("held", ["reciprocal_claims_require_independent_effect_evidence"], context);
  if (review.originPriority === "unresolved" || review.independence === "unresolved") {
    return decision("pending", ["origin_priority_or_independence_unresolved"], context);
  }
  if (review.historicalOverlap === "equivalent") return decision("duplicate", ["equivalent_same_purpose_recognition_established"], context);
  return decision("transfer-demonstrated", [
    "earlier_attributed_mathematical_construction_used_in_distinct_accepted_proof",
    "incremental_band_not_calibrated",
  ], context);
}

// The replay owner supplies the same ordered evidence stream, never an award amount.
export function captureTransferStream(inputs) {
  const seen = new Map();
  const evaluated = inputs.map(evaluateTransfer);
  const equivalent = new Set(evaluated.filter(decision => decision.status === "duplicate" && decision.accounting === "equivalent")
    .map(decision => decision.workId));
  // Collisions are judged over the whole stream, so arrival order never picks the credited work or actor.
  const worksByTarget = new Map(), actorsByWork = new Map();
  for (const { status, targetScopeId, workId, sourceActor } of evaluated) {
    if (status !== "transfer-demonstrated" || equivalent.has(workId)) continue;
    worksByTarget.set(targetScopeId, (worksByTarget.get(targetScopeId) ?? new Set()).add(workId));
    actorsByWork.set(workId, (actorsByWork.get(workId) ?? new Set()).add(sourceActor));
  }
  return evaluated.map(decision => {
    if (decision.status !== "transfer-demonstrated") return decision;
    const { targetScopeId, workId } = decision;
    if (equivalent.has(workId)) {
      return { ...decision, status: "duplicate", accounting: "equivalent", reasons: ["equivalent_same_purpose_recognition_established"] };
    }
    if (worksByTarget.get(targetScopeId).size > 1) {
      return { ...decision, status: "held", reasons: ["distinct_effects_in_same_target_need_canonical_overlap_mapping"] };
    }
    if (actorsByWork.get(workId).size > 1) {
      return { ...decision, status: "held", reasons: ["same_effect_attributed_to_distinct_origin_actors"] };
    }
    // Same work and same origin actor: one capture, the rest are replays. Which copy is the representative is
    // positional, but the credited work and actor are not.
    if (seen.has(workId)) return { ...decision, status: "duplicate", reasons: ["same_scoped_transfer_already_captured"] };
    seen.set(workId, workId);
    return decision;
  });
}
