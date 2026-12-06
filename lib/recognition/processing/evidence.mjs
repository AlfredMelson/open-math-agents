import { evaluateAutomated, policyBinding, sha256 } from "../automated/evaluate.mjs";
import { adaptRepositoryEvidence } from "../implementation/repository-evidence.mjs";
import { evaluateTransfer } from "../implementation/transfer.mjs";
import { preparedEvidence } from "./source-preparation.mjs";
import { assessMathematicalObservation } from "./mathematical-effects.mjs";

export const identifier = value => typeof value === "string" && /^[a-z0-9][a-z0-9_.:-]{0,159}$/.test(value);
export const digestValue = value => typeof value === "string" && /^[a-f0-9]{64}$/.test(value);
export const positive = value => Number.isSafeInteger(value) && value > 0;
export const shape = (object, fields) => object !== null && typeof object === "object" && !Array.isArray(object)
  && Object.keys(object).length === fields.length && fields.every(field => Object.hasOwn(object, field));

// Bound canonicalization work before hashing a custody page or processing a record.
export function canonical(value, maxBytes = 32_768) {
  const tokens = [];
  let size = 0;
  const push = part => {
    size += Buffer.byteLength(part);
    if (size > maxBytes) throw new RangeError("processing evidence is too large");
    tokens.push(part);
  };
  function visit(item, depth) {
    if (depth > 16) throw new RangeError("processing evidence is nested too deeply");
    if (item === null || typeof item === "boolean" || Number.isSafeInteger(item) || typeof item === "string") {
      if (typeof item === "string" && item.length > maxBytes - size) throw new RangeError("processing evidence is too large");
      push(JSON.stringify(item));
      return;
    }
    if (Array.isArray(item)) {
      if (item.length > maxBytes - size) throw new RangeError("processing evidence is too large");
      push("[");
      for (let index = 0; index < item.length; index += 1) {
        if (index) push(",");
        visit(item[index], depth + 1);
      }
      push("]");
      return;
    }
    if (item === undefined || Object.getPrototypeOf(item) !== Object.prototype) throw new TypeError("expected bounded JSON evidence");
    const keys = Object.keys(item).sort();
    if (keys.length > maxBytes - size) throw new RangeError("processing evidence is too large");
    push("{");
    keys.forEach((key, index) => {
      if (index) push(",");
      push(JSON.stringify(key));
      push(":");
      visit(item[key], depth + 1);
    });
    push("}");
  }
  visit(value, 0);
  return tokens.join("");
}

function normalizedEvidence(kind, value) {
  if (kind === "repository") return adaptRepositoryEvidence(value);
  if (["transfer", "proof-replacement", "complete-proof"].includes(kind)) return preparedEvidence(kind, value);
  if (kind === "automated" || kind === "mathematical") return value;
  if (kind === "unsupported" && shape(value, ["category", "artifactSha256", "targetId"])
      && /^[A-F]\d{2}$/.test(value.category) && digestValue(value.artifactSha256) && identifier(value.targetId)) return value;
  throw new TypeError("unsupported event envelope");
}

export function capturedRecord(event) {
  if (!shape(event, ["locator", "revision", "kind", "evidence"])
      || !identifier(event.locator) || !identifier(event.revision)) throw new TypeError("invalid source event");
  const evidence = normalizedEvidence(event.kind, event.evidence);
  const snapshot = canonical(evidence);
  return { locator: event.locator, revision: event.revision, kind: event.kind, evidence: JSON.parse(snapshot),
    snapshot,
    contentDigest: sha256(canonical(["lts.processing-event.v1", event.kind, snapshot], 65_536)) };
}

export const capturedPageDigest = rows => sha256(canonical(["lts.processing-page.v1",
  rows.map(row => [row.locator, row.revision, row.contentDigest])], 131_072));

function pending(reason, detail = {}) {
  return { ...policyBinding, status: "pending", reasons: [reason], valuation: null, earned: false,
    issuanceEnabled: false, ...detail };
}

function scopedWork(workId, purposeId, targetId, artifactSha256) {
  if (![workId, purposeId].every(identifier) || typeof targetId !== "string"
      || !/^[A-Za-z0-9_][A-Za-z0-9_.:'-]{0,159}$/.test(targetId) || !digestValue(artifactSha256)) return null;
  const alias = sha256(canonical(["lts.processing-artifact-purpose.v1", targetId, artifactSha256, purposeId]));
  return { workId, purposeId, targetId, alias };
}

function stableGitHubActors(ids) {
  return Array.isArray(ids) && ids.length > 0 && ids.every(id => typeof id === "string"
    && /^github:[1-9][0-9]{0,19}$/.test(id) && BigInt(id.slice(7)) <= 18446744073709551615n);
}

export function decideRecord(row, lane, evaluationTrust) {
  const evidence = row.evidence;
  if (row.kind === "automated") {
    // Historic fixture capture is rate-free. Omitting identity and accounting
    // makes this call authenticate source only and exit before valuation.
    const rateFree = lane === "historical";
    const body = evidence?.source?.body;
    if (body?.type === "matched-benchmark" && !stableGitHubActors(body.sourceActorIds)) {
      return { result: pending("stable_provider_actor_ids_unresolved", { category: "E02" }), work: null };
    }
    const actual = evaluateAutomated(rateFree ? { source: evidence?.source } : evidence, evaluationTrust);
    const work = actual.sourceDigest
      ? scopedWork(body.workId, body.purposeId, body.targetId, body.candidateArtifactSha256 ?? body.statementSha256)
      : null;
    if (rateFree) {
      return { result: pending("historical_rate_free", { category: actual.category ?? null,
        sourceDigest: actual.sourceDigest ?? null }), work };
    }
    return { result: actual, work };
  }
  if (row.kind === "transfer") {
    const actual = evaluateTransfer(evidence);
    const work = scopedWork(actual.workId, actual.purpose, evidence.link?.target, evidence.link?.effect);
    const result = {
      ...actual,
      categories: ["C02", "C07"],
      ...(work ? { observedEffect: "attributed_strategy_in_distinct_accepted_derivation", observedEffectId: work.workId } : {}),
    };
    return { result, work };
  }
  if (row.kind === "complete-proof") {
    const { release, scope } = evidence;
    const targetId = release.verification.problem;
    const work = scopedWork(scope?.claimScopeId ?? release.artifact?.identity,
      "complete-proof-review", targetId, release.artifact?.sha256);
    const reason = !scope ? "exact_accepted_direct_claim_publication_unresolved"
      : scope.publicationKind === "replacement" ? "existing_published_proof_method_value_unresolved"
      : "no_calibrated_complete_proof_valuation_rule";
    return { result: pending(reason, { category: null, targetId, verification: release.verification.status,
      sourceActor: release.roles.submitter?.providerAccountId ?? null,
      ...(scope ? {
        candidateCategories: ["A01", "A02"], proofScope: scope,
        proofArtifact: release.artifact, proofLanding: release.publication.landed,
        verificationEvidence: release.verification.provenance,
        gaps: [...release.gaps, "mathematical_priority_and_distinct_value_unresolved",
          "ordinary_checked_statement_tree_not_retained"],
      } : {}),
    }), work };
  }
  if (row.kind === "repository" || row.kind === "proof-replacement") {
    const release = row.kind === "repository" ? evidence : evidence.release;
    const comparison = evidence.comparison ?? null;
    const measured = comparison?.passesLegacyGate === true;
    const targetId = release.verification.problem;
    const purpose = measured ? "proof-length-review" : "supplemental-repository-review";
    const work = scopedWork(release.artifact?.identity, purpose, targetId, release.artifact?.sha256);
    const reason = measured ? "legacy_lexical_gate_met_supplemental_value_unresolved"
      : comparison ? "legacy_lexical_gate_not_met" : "supplemental_category_unresolved";
    const observedEffectId = measured ? "proof-replacement:" + sha256(canonical([
      "lts.e01-exact-replacement.v1", release.repository.id, comparison.statementDigest,
      comparison.incumbentDigest, comparison.candidateDigest,
    ])) : null;
    return { result: pending(reason, {
      targetId, category: measured ? "E01" : null, verification: release.verification.status,
      sourceActor: release.roles.submitter?.providerAccountId ?? null,
      ...(comparison ? { comparison } : {}),
      ...(observedEffectId ? { observedEffectId } : {}),
    }), work };
  }
  const { category, artifactSha256, targetId } = evidence;
  const workId = "pending:" + sha256(canonical([targetId, artifactSha256, category]));
  return { result: pending("no_automated_valuation_rule", { category, targetId }),
    work: scopedWork(workId, "unsupported-category:" + category.toLowerCase(), targetId, artifactSha256) };
}

const boundAccounting = new Set(["ready_for_authorized_local_shadow_writer",
  "equivalent_prior_recognition", "accounting_incomplete_or_conflicting"]);

// These dispositions follow source authentication and successful benchmark validation.
const validatedBenchmarkReasons = new Set(["canonical_beneficiary_or_joint_ownership_unresolved",
  "matched_repeats_below_limited_threshold", "no_automated_exceptional_rule"]);

export function assessRecord(row, lane, trust, mathematical) {
  if (row.kind === "mathematical") return assessMathematicalObservation(row.evidence, lane, trust, mathematical);
  const { work, result } = decideRecord(row, lane, trust);
  const evidence = row.evidence;
  const source = row.kind === "automated" ? evidence?.source?.body : null;
  const routing = work ?? (source && scopedWork(source.workId, source.purposeId, source.targetId,
    source.candidateArtifactSha256 ?? source.statementSha256));
  const authenticated = Boolean(work);
  const sourceActors = work && source && Array.isArray(source.sourceActorIds) ? source.sourceActorIds
    : [result.sourceActor, result.downstreamActor].filter(Boolean);
  const comparable = source?.type === "matched-benchmark" && [source.baselineArtifactSha256,
    source.candidateArtifactSha256, source.workloadSha256, source.toolchainSha256, source.protocolSha256].every(digestValue);
  const comparison = comparable
    ? sha256(canonical(["lts.e02-comparison.v1", source.purposeId, source.baselineArtifactSha256,
      source.candidateArtifactSha256, source.workloadSha256, source.toolchainSha256, source.protocolSha256])) : null;
  const scopeDigest = result.resultDigest && result.reasons.some(reason => boundAccounting.has(reason))
    ? evidence.accounting?.body?.scopeDigest ?? null : null;
  // Index routing hints even if trust changes between capture and review.
  // A hint cannot hold an entitlement until both observations are authenticated.
  const transition = comparable ? sha256(canonical(["lts.e02-transition.v1",
    source.baselineArtifactSha256, source.candidateArtifactSha256])) : null;
  const comparisonSource = authenticated && comparable
      && (result.resultDigest || result.reasons.some(reason => validatedBenchmarkReasons.has(reason))) ? {
    baselineArtifactSha256: source.baselineArtifactSha256, candidateArtifactSha256: source.candidateArtifactSha256,
    workloadSha256: source.workloadSha256, toolchainSha256: source.toolchainSha256, protocolSha256: source.protocolSha256,
  } : null;
  return { work: routing, result, authenticated, sourceActors, comparison, transition, comparisonSource, scopeDigest };
}

export function captureDisposition({ work, result }) {
  const identity = work ? { workId: work.workId, purposeId: work.purposeId, targetId: work.targetId } : {};
  if (!result.resultDigest) return { ...result, ...identity };
  // Persist the calculation as evidence. Page responses cannot carry writer-ready data.
  return { ...result, ...identity, status: "held", reasons: ["complete_effect_review_required"],
    valuation: null, resultDigest: null };
}
