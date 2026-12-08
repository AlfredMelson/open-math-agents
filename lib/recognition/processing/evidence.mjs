import { evaluateAutomated, policyBinding, sha256 } from "../automated/evaluate.mjs";
import { adaptRepositoryEvidence } from "../implementation/repository-evidence.mjs";
import { e01AcceptedRelease } from "../implementation/e01.mjs";
import { evaluateTransfer } from "../implementation/transfer.mjs";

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
  if (kind === "transfer") {
    if (!shape(value, ["origin", "use", "link", "review"])) throw new TypeError("invalid transfer evidence input");
    return { origin: adaptRepositoryEvidence(value.origin), use: adaptRepositoryEvidence(value.use),
      link: value.link, review: value.review };
  }
  if (kind === "automated") return value;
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
    contentDigest: sha256(canonical(["lts.processing-event.v1", event.kind, snapshot], 65_536)) };
}

export const capturedPageDigest = rows => sha256(canonical(["lts.processing-page.v1",
  rows.map(row => [row.locator, row.revision, row.contentDigest])], 131_072));

function pending(reason, detail = {}) {
  return { ...policyBinding, status: "pending", reasons: [reason], valuation: null, earned: false,
    issuanceEnabled: false, ...detail };
}

function scopedWork(workId, purposeId, targetId, artifactSha256) {
  if (![workId, purposeId, targetId].every(identifier) || !digestValue(artifactSha256)) return null;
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
    const result = actual.status === "transfer-demonstrated"
      ? { ...actual, status: "pending", reasons: [...actual.reasons, "supplemental_valuation_unresolved"] } : actual;
    return { result, work };
  }
  if (row.kind === "repository") {
    const targetId = evidence.verification.problem;
    const exactProof = e01AcceptedRelease(evidence);
    const purpose = exactProof ? "proof-length-review" : "supplemental-repository-review";
    const work = scopedWork(evidence.artifact?.identity, purpose, targetId, evidence.artifact?.sha256);
    return { result: pending(exactProof ? "existing_release_observed_supplemental_value_unresolved" : "supplemental_category_unresolved", {
      targetId, category: exactProof ? "E01" : null, verification: evidence.verification.status,
      sourceActor: evidence.roles.submitter?.providerAccountId ?? null,
    }), work };
  }
  const { category, artifactSha256, targetId } = evidence;
  const workId = "pending:" + sha256(canonical([targetId, artifactSha256, category]));
  return { result: pending("no_automated_valuation_rule", { category, targetId }),
    work: scopedWork(workId, "unsupported-category:" + category.toLowerCase(), targetId, artifactSha256) };
}
