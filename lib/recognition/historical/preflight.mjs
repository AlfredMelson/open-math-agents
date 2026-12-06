import { createHash, verify } from "node:crypto";

// Pins from the frozen historical review package. Its policy is rate-free here.
const scopeDigest = "71bd799cd00b710942b3f9609f7a28f78c6099e982787b42faf662d0d4cc2f86";
const readinessDigest = "37df8c3eb9149ec52848c6335ee0eacfa92a11260d71f627aae1fb62eaf4556f";
const ruleset = Object.freeze({
  revision: "1.2.0-proposed",
  bindingDigest: "300f5faaf8a199ddce3de2cd85a34f1f2986b2c37e05ebb4c8f9b776e44797a6",
});
const purpose = "isolated-rate-free-recognition-review";
const visibility = "restricted-reviewers-only";
const reference = /^[A-Za-z0-9][A-Za-z0-9_.:/@#-]{0,255}$/;
const digest = /^[a-f0-9]{64}$/;
const sha256 = bytes => createHash("sha256").update(bytes).digest("hex");

function requireThat(condition, code) {
  if (!condition) throw new Error(code);
}

function exactFields(value, fields) {
  if (!value || typeof value !== "object" || Array.isArray(value)) return false;
  const expected = fields.split(" ");
  return Object.keys(value).length === expected.length && expected.every(field => Object.hasOwn(value, field));
}

function references(record, fields) {
  return fields.split(" ").every(field => typeof record[field] === "string" && reference.test(record[field]));
}

function utc(value) {
  if (typeof value !== "string" || !/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$/.test(value)) return NaN;
  const parsed = Date.parse(value);
  return Number.isFinite(parsed) && new Date(parsed).toISOString().replace(".000Z", "Z") === value ? parsed : NaN;
}

function sealedScope(scopeBytes) {
  requireThat(Buffer.isBuffer(scopeBytes) && sha256(scopeBytes) === scopeDigest, "scope_seal_mismatch");
  return JSON.parse(scopeBytes);
}

export function planHistoricalSources(scopeBytes) {
  const scope = sealedScope(scopeBytes);
  const sources = { ...scope.sources, ...scope.supportingContext };
  return {
    scopeDigest,
    repository: scope.repository,
    permittedPurpose: purpose,
    sourcePinCount: Object.keys(sources).length,
    limits: scope.limits,
    coverage: {
      ordinaryPublications: {
        state: "sealed-window-membership-only",
        boundType: "first-parent-git-objects",
        windows: scope.laneA.windows.map(({ name, previousExclusive, lastInclusive, prNumbers }) => ({
          name, previousExclusive, lastInclusive, publications: prNumbers.length,
        })),
        generalCoverage: "unknown",
      },
      retainedDossiers: {
        state: "selected-public-dossiers-only",
        observations: scope.laneB.observationsInOrder.length,
        dossiers: new Set(scope.laneB.observationsInOrder.map(([, dossier]) => dossier)).size,
        effectiveCutoff: null,
        generalCoverage: "unknown",
      },
      publicReviewInventory: {
        state: "outside-pilot-date-labelled-inventory",
        observedDates: ["2026-12-01", "2026-12-03"],
        observations: 409,
        effectiveCutoff: null,
        generalCoverage: "unknown",
      },
      batchAndSiteReceipts: { state: "owner-custody-and-completeness-unresolved", effectiveCutoff: null },
      nestedReductions: { state: "route-closure-and-lineage-completeness-unresolved", effectiveCutoff: null },
      privateNotesWikiAndOperations: { state: "outside-pilot-scope", effectiveCutoff: null },
      accounting: {
        state: "no-same-cut-comparison",
        investigationCutoffExclusive: "2026-12-04T00:00:00Z",
        effectiveCutoff: null,
        comparableContributorBalances: 0,
      },
    },
  };
}

export function historicalAuthorizationMessage(role, actorId, authorizationDigest) {
  requireThat(["maintainer", "custodian", "reviewAuthority"].includes(role)
    && typeof actorId === "string" && reference.test(actorId)
    && typeof authorizationDigest === "string" && digest.test(authorizationDigest), "invalid_attestation_binding");
  return Buffer.from(`lts.historical-intake-preflight.v1\n${role}\n${actorId}\n${authorizationDigest}\n`);
}

function checkRole(trust, used, actorId, role, start, end) {
  const grant = trust.get(actorId);
  requireThat(grant?.role === role && grant.publicKey?.type === "public"
    && grant.publicKey.asymmetricKeyType === "ed25519"
    && utc(grant.activeFrom) <= start && end <= utc(grant.activeUntil), "actor_grant_missing_or_inactive");
  for (const [otherActorId, otherKey] of used) {
    requireThat(otherActorId === actorId || !grant.publicKey.equals(otherKey), "actor_key_reused_across_identities");
  }
  used.set(actorId, grant.publicKey);
  return grant.publicKey;
}

function checkSignature(receipt, key, role, actorId, authorizationDigest) {
  requireThat(exactFields(receipt, "actorId signature") && receipt.actorId === actorId
    && typeof receipt.signature === "string" && /^[A-Za-z0-9_-]{86}$/.test(receipt.signature), "attestation_binding_mismatch");
  const bytes = Buffer.from(receipt.signature, "base64url");
  requireThat(bytes.toString("base64url") === receipt.signature
    && verify(null, historicalAuthorizationMessage(role, actorId, authorizationDigest), key, bytes), "attestation_signature_invalid");
}

// `trust` is supplied out of band by the operator. This module cannot open any
// source/case paths, start intake, allocate resources, or post a decision.
export function preflightHistoricalIntake({ scopeBytes, authorizationBytes, receipts, trust, nowMs = Date.now() } = {}) {
  const closed = blocker => ({ status: "closed", blocker, intakeEnabled: false });
  if (!Buffer.isBuffer(authorizationBytes)) return closed("scoped_authorization_missing");
  if (!(trust instanceof Map) || !exactFields(receipts, "maintainer custodian reviewAuthority")) {
    return closed("independent_authorization_receipts_missing");
  }
  try {
    const scope = sealedScope(scopeBytes);
    requireThat(authorizationBytes.length <= 32768, "authorization_too_large");
    const authorization = JSON.parse(authorizationBytes);
    requireThat(exactFields(authorization,
      "schema status authorizationId purpose scopeSha256 readinessSha256 ruleset effectiveAt expiresAt maintainer operator custody reviewerAssignments"), "authorization_shape_invalid");
    const { maintainer, operator, custody, reviewerAssignments } = authorization;
    requireThat(authorization.schema === "lts.historical-pilot.authorization.v1"
      && authorization.status === "approved" && authorization.purpose === purpose
      && references(authorization, "authorizationId"), "scoped_authorization_missing");
    requireThat(authorization.scopeSha256 === scopeDigest && authorization.readinessSha256 === readinessDigest
      && exactFields(authorization.ruleset, "revision bindingDigest")
      && authorization.ruleset.revision === ruleset.revision
      && authorization.ruleset.bindingDigest === ruleset.bindingDigest, "scope_or_ruleset_binding_mismatch");
    const starts = utc(authorization.effectiveAt);
    const ends = utc(authorization.expiresAt);
    requireThat(Number.isFinite(nowMs) && starts < ends && starts <= nowMs && nowMs < ends, "authorization_inactive");
    requireThat(exactFields(maintainer, "actorId approvalRef") && references(maintainer, "actorId approvalRef")
      && exactFields(operator, "actorId appointmentRef") && references(operator, "actorId appointmentRef"), "maintainer_or_operator_missing");
    requireThat(exactFields(custody, "actorId approvalRef accessGroupRef retentionUntil disposalPlanRef incidentOwnerRef storage visibility sources")
      && references(custody, "actorId approvalRef accessGroupRef disposalPlanRef incidentOwnerRef")
      && custody.storage === "isolated-local" && custody.visibility === visibility
      && ends <= utc(custody.retentionUntil), "custody_or_retention_invalid");
    const sourcePins = { ...scope.sources, ...scope.supportingContext };
    requireThat(exactFields(custody.sources, Object.keys(sourcePins).join(" ")), "source_membership_mismatch");
    for (const [source, sourceSha256] of Object.entries(sourcePins)) {
      const record = custody.sources[source];
      requireThat(exactFields(record, "sourceSha256 custodyRef provenance visibility allowedUse")
        && record.sourceSha256 === sourceSha256 && references(record, "custodyRef") && record.provenance === "retained-public"
        && record.visibility === visibility && record.allowedUse === purpose, "source_custody_mismatch");
    }
    requireThat(references(receipts.reviewAuthority ?? {}, "actorId"), "review_authority_missing");
    const used = new Map();
    const authorizationDigest = sha256(authorizationBytes);
    for (const [role, actorId] of [["maintainer", maintainer.actorId], ["custodian", custody.actorId],
      ["reviewAuthority", receipts.reviewAuthority.actorId]]) {
      const key = checkRole(trust, used, actorId, role, starts, ends);
      checkSignature(receipts[role], key, role, actorId, authorizationDigest);
    }
    checkRole(trust, used, operator.actorId, "operator", starts, ends);
    const permittedDossiers = new Set(scope.laneB.observationsInOrder.map(([, dossier]) => dossier));
    const assigned = new Set();
    requireThat(Array.isArray(reviewerAssignments) && reviewerAssignments.length > 0
      && reviewerAssignments.length <= scope.limits.firstReviews, "first_review_tranche_out_of_bounds");
    for (const assignment of reviewerAssignments) {
      requireThat(exactFields(assignment, "dossierId primary secondary")
        && permittedDossiers.has(assignment.dossierId) && !assigned.has(assignment.dossierId), "dossier_assignment_out_of_scope");
      const { primary, secondary } = assignment;
      for (const reviewer of [primary, secondary]) {
        requireThat(exactFields(reviewer, "actorId appointmentRef independenceRef")
          && references(reviewer, "actorId appointmentRef independenceRef"), "reviewer_appointment_missing");
        checkRole(trust, used, reviewer.actorId, "reviewer", starts, ends);
      }
      requireThat(primary.actorId !== secondary.actorId && primary.independenceRef !== secondary.independenceRef,
        "reviewers_not_independent");
      assigned.add(assignment.dossierId);
    }
    return {
      status: "preflight-passed", authorizationDigest, scopeDigest, assignedDossiers: assigned.size,
      expiresAt: authorization.expiresAt, intakeEnabled: false,
    };
  } catch (error) {
    // Never echo raw authorization or source input into a public report.
    return closed(/^[a-z_]+$/.test(error.message) ? error.message : "authorization_unreadable");
  }
}
