import assert from "node:assert/strict";
import { createHash, generateKeyPairSync, sign } from "node:crypto";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import {
  historicalAuthorizationMessage, planHistoricalSources, preflightHistoricalIntake,
} from "../lib/recognition/historical/preflight.mjs";

const scopeBytes = readFileSync(new URL("./fixtures/recognition-historical/execution-manifest.json", import.meta.url));
const unsignedBytes = readFileSync(new URL("./fixtures/recognition-historical/authorization.unsigned.json", import.meta.url));
const nowMs = Date.parse("2026-12-10T12:00:00Z");
const actors = [
  ["test:maintainer", "maintainer"], ["test:custodian", "custodian"], ["test:review-authority", "reviewAuthority"],
  ["test:operator", "operator"], ["test:reviewer-a", "reviewer"], ["test:reviewer-b", "reviewer"],
];
const keys = new Map(actors.map(([actorId]) => [actorId, generateKeyPairSync("ed25519")]));

function fixture(change = () => {}) {
  const authorization = JSON.parse(unsignedBytes);
  Object.assign(authorization, {
    status: "approved", authorizationId: "test:authorization", effectiveAt: "2026-12-10T10:00:00Z", expiresAt: "2026-12-10T13:00:00Z",
    maintainer: { actorId: "test:maintainer", approvalRef: "test:maintainer-approval" },
    operator: { actorId: "test:operator", appointmentRef: "test:operator-ref" },
  });
  Object.assign(authorization.custody, {
    actorId: "test:custodian", approvalRef: "test:custodian-approval", accessGroupRef: "test:access",
    retentionUntil: "2026-12-11T00:00:00Z", disposalPlanRef: "test:disposal", incidentOwnerRef: "test:incident",
  });
  for (const [index, source] of Object.values(authorization.custody.sources).entries()) {
    source.custodyRef = `test:source:${index}`;
  }
  for (const [index, assignment] of authorization.reviewerAssignments.entries()) {
    assignment.primary = { actorId: "test:reviewer-a", appointmentRef: `test:appointment-a:${index}`, independenceRef: `test:independence-a:${index}` };
    assignment.secondary = { actorId: "test:reviewer-b", appointmentRef: `test:appointment-b:${index}`, independenceRef: `test:independence-b:${index}` };
  }
  change(authorization);
  const authorizationBytes = Buffer.from(JSON.stringify(authorization));
  const authorizationDigest = createHash("sha256").update(authorizationBytes).digest("hex");
  const trust = new Map(actors.map(([actorId, role]) => [actorId, {
    role, publicKey: keys.get(actorId).publicKey, activeFrom: "2026-12-01T00:00:00Z", activeUntil: "2026-12-12T00:00:00Z",
  }]));
  const receipts = Object.fromEntries(actors.slice(0, 3).map(([actorId, role]) => [role, {
    actorId, signature: sign(null, historicalAuthorizationMessage(role, actorId, authorizationDigest), keys.get(actorId).privateKey).toString("base64url"),
  }]));
  return { scopeBytes, authorizationBytes, receipts, trust, nowMs };
}

function assertClosed(input, blocker) {
  assert.deepEqual(preflightHistoricalIntake(input), { status: "closed", blocker, intakeEnabled: false });
}

test("the retained coverage plan separates exact Git bounds and observed dates from unknown effective coverage", () => {
  const plan = planHistoricalSources(scopeBytes);
  assert.equal(plan.sourcePinCount, 12);
  assert.deepEqual(plan.limits, {
    laneAObservations: 20, laneBObservations: 10, laneBDossiers: 9, firstReviews: 6, staffMinutes: 240, manualEscalations: 10,
  });
  const { ordinaryPublications, retainedDossiers, publicReviewInventory, batchAndSiteReceipts, nestedReductions, accounting } = plan.coverage;
  assert.equal(ordinaryPublications.windows[0].lastInclusive, ordinaryPublications.windows[1].previousExclusive);
  assert.deepEqual(ordinaryPublications.windows.map(window => window.publications), [10, 10]);
  assert.equal(ordinaryPublications.generalCoverage, "unknown");
  assert.equal(retainedDossiers.observations, 10);
  assert.equal(retainedDossiers.dossiers, 9);
  assert.equal(publicReviewInventory.observations, 409);
  for (const route of [retainedDossiers, publicReviewInventory, batchAndSiteReceipts, nestedReductions, accounting]) {
    assert.equal(route.effectiveCutoff, null);
  }
  assert.equal(accounting.investigationCutoffExclusive, "2026-12-04T00:00:00Z");
  assert.equal(accounting.comparableContributorBalances, 0);
  assert.throws(() => planHistoricalSources(Buffer.concat([scopeBytes, Buffer.from("\n")])), /scope_seal_mismatch/);
});

test("absent or unsigned authorization stays closed even with trusted synthetic keys", () => {
  assertClosed(undefined, "scoped_authorization_missing");
  assertClosed({ scopeBytes, authorizationBytes: unsignedBytes }, "independent_authorization_receipts_missing");
  assertClosed({ ...fixture(), authorizationBytes: unsignedBytes }, "scoped_authorization_missing");
});

test("synthetic complete receipt chain passes only metadata preflight", () => {
  const input = fixture();
  const result = preflightHistoricalIntake(input);
  assert.deepEqual(result, {
    status: "preflight-passed",
    authorizationDigest: createHash("sha256").update(input.authorizationBytes).digest("hex"),
    scopeDigest: planHistoricalSources(scopeBytes).scopeDigest,
    assignedDossiers: 6, expiresAt: "2026-12-10T13:00:00Z", intakeEnabled: false,
  });
});

test("exact scope, readiness, ruleset, and rate-free boundary resist signed expansion", () => {
  assertClosed({ ...fixture(), scopeBytes: Buffer.from("{}") }, "scope_seal_mismatch");
  for (const field of ["scopeSha256", "readinessSha256"]) {
    assertClosed(fixture(auth => { auth[field] = "0".repeat(64); }), "scope_or_ruleset_binding_mismatch");
  }
  assertClosed(fixture(auth => { auth.ruleset.revision = "2.0.0-proposed"; }), "scope_or_ruleset_binding_mismatch");
  assertClosed(fixture(auth => { auth.points = true; }), "authorization_shape_invalid");
  assertClosed(fixture(auth => { auth.purpose = "settlement"; }), "scoped_authorization_missing");
});

test("scope cannot add, replace or drop a source or relax custody", () => {
  assertClosed(fixture(auth => { auth.custody.sources["team-notes.json"] = {}; }), "source_membership_mismatch");
  assertClosed(fixture(auth => { delete auth.custody.sources["public-pins.json"]; }), "source_membership_mismatch");
  assertClosed(fixture(auth => { auth.custody.sources["public-pins.json"].sourceSha256 = "f".repeat(64); }), "source_custody_mismatch");
  assertClosed(fixture(auth => { auth.custody.sources["public-pins.json"].visibility = "public"; }), "source_custody_mismatch");
  assertClosed(fixture(auth => { auth.custody.retentionUntil = "2026-12-10T12:59:59Z"; }), "custody_or_retention_invalid");
  assertClosed(fixture(auth => { auth.custody.visibility = "public"; }), "custody_or_retention_invalid");
});

test("receipts bind raw authorization, issuer role and separate trusted Ed25519 keys", () => {
  const input = fixture();
  const altered = Buffer.concat([input.authorizationBytes, Buffer.from("\n")]);
  assertClosed({ ...input, authorizationBytes: altered }, "attestation_signature_invalid");
  assertClosed({ ...input, receipts: { ...input.receipts, custodian: input.receipts.maintainer } }, "attestation_binding_mismatch");
  input.trust.set("test:custodian", { ...input.trust.get("test:custodian"), publicKey: input.trust.get("test:maintainer").publicKey });
  assertClosed(input, "actor_key_reused_across_identities");
});

test("approved interval and all named role grants must cover the entire run", () => {
  const input = fixture();
  assertClosed({ ...input, nowMs: Date.parse("2026-12-10T13:00:00Z") }, "authorization_inactive");
  assertClosed(fixture(auth => { auth.effectiveAt = "2026-12-10T11:00:00-03:00"; }), "authorization_inactive");
  input.trust.set("test:operator", { ...input.trust.get("test:operator"), activeUntil: "2026-12-10T12:30:00Z" });
  assertClosed(input, "actor_grant_missing_or_inactive");
});

test("reviewers must be delegated, independent and assigned only within the six-review tranche", () => {
  assertClosed(fixture(auth => { auth.reviewerAssignments = []; }), "first_review_tranche_out_of_bounds");
  assertClosed(fixture(auth => { auth.reviewerAssignments.push(auth.reviewerAssignments[0]); }), "first_review_tranche_out_of_bounds");
  assertClosed(fixture(auth => { auth.reviewerAssignments[0].dossierId = "new-dossier"; }), "dossier_assignment_out_of_scope");
  assertClosed(fixture(auth => { auth.reviewerAssignments[0].dossierId = auth.reviewerAssignments[1].dossierId; }), "dossier_assignment_out_of_scope");
  assertClosed(fixture(auth => { auth.reviewerAssignments[0].primary.actorId = "test:operator"; }), "actor_grant_missing_or_inactive");
  assertClosed(fixture(auth => { auth.reviewerAssignments[0].primary.actorId = "test:reviewer-b"; }), "reviewers_not_independent");
  assertClosed(fixture(auth => { auth.reviewerAssignments[0].primary.independenceRef = null; }), "reviewer_appointment_missing");
  const input = fixture();
  input.trust.set("test:reviewer-b", { ...input.trust.get("test:reviewer-a") });
  assertClosed(input, "actor_key_reused_across_identities");
});
