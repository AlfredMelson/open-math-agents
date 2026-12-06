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
const gitOid = value => typeof value === "string" && /^[a-f0-9]{40}$/.test(value);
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
  if (!link.originIsAncestorOfSubmittedUse || !(time(origin.publication.mergedAt) < time(use.publication.mergedAt))) {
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

function publicationKey(record) {
  return [Number.isSafeInteger(record.pr?.number) ? record.pr.number : null,
    gitOid(record.pr?.head) ? record.pr.head : null, gitOid(record.publication.landed) ? record.publication.landed : null];
}

// Evaluate the complete retained cut before choosing a display representative.
// Every observation retains its underlying transfer finding and no choice here confers entitlement.
export function captureTransferStream(inputs) {
  const evaluated = inputs.map(evaluateTransfer);
  const targets = new Map();
  const works = new Map();
  const observations = new Map();
  for (const [index, decision] of evaluated.entries()) {
    const { status, targetScopeId, workId } = decision;
    if (!workId) continue;
    const { origin, use, link, review } = inputs[index];
    const scope = JSON.stringify([link.originDigest, link.useDigest, targetScopeId]);
    const work = works.get(workId) ?? { equivalent: false, actors: new Set(), origins: new Set(),
      copiedOrigins: new Set(), disqualifiedUses: new Set(), representative: null };
    work.equivalent ||= decision.accounting === "equivalent";
    works.set(workId, work);
    if (status === "held") {
      if (review.originPriority === "copied") work.copiedOrigins.add(link.originDigest);
      if (review.independence === "rediscovered" || review.independence === "reciprocal") work.disqualifiedUses.add(scope);
      continue;
    }
    let key = null;
    if (status === "transfer-demonstrated") {
      key = JSON.stringify([scope, publicationKey(origin), publicationKey(use), decision.downstreamActor, decision.accounting]);
    }
    observations.set(index, { key, scope, originDigest: link.originDigest, work });
  }
  for (const [index, { key, scope, originDigest, work }] of observations) {
    const { targetScopeId, workId, sourceActor } = evaluated[index];
    if (!work.equivalent && (work.copiedOrigins.has(originDigest) || work.disqualifiedUses.has(scope))) continue;
    const target = targets.get(targetScopeId) ?? new Set();
    target.add(workId);
    targets.set(targetScopeId, target);
    work.actors.add(sourceActor);
    work.origins.add(originDigest);
    if (key !== null && (work.representative === null || key < work.representative)) work.representative = key;
  }
  const contested = new Set();
  for (const target of targets.values()) {
    if (target.size > 1) for (const workId of target) contested.add(workId);
  }
  const represented = new Set();
  return evaluated.map((decision, index) => {
    if (decision.status !== "transfer-demonstrated") return decision;
    const { workId } = decision;
    const observation = observations.get(index);
    const { work } = observation;
    if (work.equivalent) {
      return { ...decision, status: "duplicate", accounting: "equivalent", reasons: ["equivalent_same_purpose_recognition_established"] };
    }
    const conflicts = [];
    if (work.copiedOrigins.has(observation.originDigest)) conflicts.push("earlier_equivalent_origin_disputes_priority");
    if (work.disqualifiedUses.has(observation.scope)) conflicts.push("bound_use_independence_disputed");
    if (contested.has(workId)) conflicts.push("distinct_effects_in_same_target_need_canonical_overlap_mapping");
    if (work.actors.size > 1) conflicts.push("conflicting_source_attribution_for_same_effect");
    if (work.origins.size > 1) conflicts.push("conflicting_exact_origin_for_same_effect");
    if (conflicts.length) {
      return { ...decision, status: "held", reasons: [...decision.reasons, ...conflicts] };
    }
    if (observation.key !== work.representative || represented.has(workId)) {
      return { ...decision, status: "duplicate", reasons: [...decision.reasons, "same_scoped_transfer_already_captured"] };
    }
    represented.add(workId);
    return decision;
  });
}
