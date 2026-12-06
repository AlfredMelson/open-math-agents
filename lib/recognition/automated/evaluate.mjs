import { createHash, sign, verify } from "node:crypto";
import { readFileSync } from "node:fs";

const policyBytes = readFileSync(new URL("./policy.json", import.meta.url));
const policy = JSON.parse(policyBytes);
const seal = JSON.parse(readFileSync(new URL("./policy.seal.json", import.meta.url)));
export const ordinaryBandAmounts = Object.freeze(Object.fromEntries(
  Object.entries(policy.bands).filter(([, amount]) => amount !== null),
));
export const sha256 = value => createHash("sha256").update(value).digest("hex");
if (sha256(policyBytes) !== seal.artifactSha256 || policy.mode !== "local-shadow-only"
    || policy.issuanceEnabled !== false || policy.earned !== false) {
  throw new Error("Unsealed or issuing policy");
}
export const policyBinding = Object.freeze({
  policyId: policy.policyId,
  policyRevision: policy.policyRevision,
  policyDigest: seal.artifactSha256,
});

const digest = value => typeof value === "string" && /^[a-f0-9]{64}$/.test(value);
const id = value => typeof value === "string" && /^[a-z0-9][a-z0-9_.:-]{0,159}$/.test(value);
const handle = value => typeof value === "string" && /^[a-z0-9](?:[a-z0-9-]{0,37}[a-z0-9])?$/.test(value);
const boundedNote = value => typeof value === "string" && value.trim().length > 0 && value.length <= 2048;
const positiveInt = value => Number.isSafeInteger(value) && value > 0;
const shape = (value, fields) => value !== null && typeof value === "object" && !Array.isArray(value)
  && Object.keys(value).length === fields.length && fields.every(field => Object.hasOwn(value, field));
const same = (left, right) => left.length === right.length && left.every((value, index) => value === right[index]);

const maxFactBytes = 16_384;

function canonical(value) {
  const tokens = [];
  let size = 0;
  function append(text) {
    size += Buffer.byteLength(text);
    if (size > maxFactBytes) throw new RangeError("Evidence exceeds the canonical size limit");
    tokens.push(text);
  }
  function visit(item, depth) {
    if (depth > 16) throw new RangeError("Evidence exceeds the nesting limit");
    if (item === null || typeof item === "boolean" || Number.isSafeInteger(item)) {
      append(JSON.stringify(item));
    } else if (typeof item === "string") {
      if (item.length > maxFactBytes - size) throw new RangeError("Evidence exceeds the canonical size limit");
      append(JSON.stringify(item));
    } else if (Array.isArray(item)) {
      if (item.length > maxFactBytes - size) throw new RangeError("Evidence exceeds the canonical size limit");
      append("[");
      for (let index = 0; index < item.length; index += 1) {
        if (index) append(",");
        visit(item[index], depth + 1);
      }
      append("]");
    } else if (item && Object.getPrototypeOf(item) === Object.prototype) {
      append("{");
      const keys = Object.keys(item);
      if (keys.length > maxFactBytes - size) throw new RangeError("Evidence exceeds the canonical size limit");
      keys.sort();
      for (let index = 0; index < keys.length; index += 1) {
        if (index) append(",");
        visit(keys[index], depth + 1);
        append(":");
        visit(item[keys[index]], depth + 1);
      }
      append("}");
    } else {
      throw new TypeError("Expected bounded JSON facts");
    }
  }
  visit(value, 0);
  return tokens.join("");
}

const factBytes = (issuer, kind, body) => Buffer.from(canonical(["lts.automated-fact.v1", issuer, kind, body]));
export const factDigest = envelope => sha256(factBytes(envelope.issuer, envelope.kind, envelope.body));

export function signedFact(issuer, kind, body, privateKey) {
  return { issuer, kind, body, signature: sign(null, factBytes(issuer, kind, body), privateKey).toString("base64") };
}

export function trustedFact(envelope, kind, trust) {
  if (!shape(envelope, ["issuer", "kind", "body", "signature"])
      || envelope.kind !== kind || !id(envelope.issuer)
      || typeof envelope.signature !== "string" || !/^[A-Za-z0-9+/]{86}==$/.test(envelope.signature)) return false;
  const authority = trust.get(envelope.issuer);
  if (authority?.kind !== kind || authority.publicKey?.asymmetricKeyType !== "ed25519") return false;
  try {
    const bytes = factBytes(envelope.issuer, kind, envelope.body);
    return verify(null, bytes, authority.publicKey, Buffer.from(envelope.signature, "base64"));
  } catch {
    return false;
  }
}

const baseFields = ["type", "workId", "purposeId", "targetId"];
const benchmarkFields = [...baseFields, "baselineArtifactSha256", "candidateArtifactSha256", "workloadSha256",
  "toolchainSha256", "protocolSha256", "baselineStatus", "assurance", "sourceActorIds", "measurements"];
const repeatFields = ["runId", "baselineCpuSeconds", "candidateCpuSeconds",
  "baselineWorkloadSha256", "candidateWorkloadSha256", "baselineToolchainSha256", "candidateToolchainSha256"];
const strategyFields = [...baseFields, "statementSha256", "proofSha256", "claimedHandle", "explicitAdoption", "priorStrategy"];

function recognizedSource(body) {
  if (!body || !id(body.workId) || !id(body.purposeId) || !id(body.targetId)) return null;
  if (body.type === "matched-benchmark" && shape(body, benchmarkFields)) return "benchmark";
  if (body.type === "strategy-transfer" && shape(body, strategyFields)) return "source";
  return null;
}

function benchmarkFacts(body, rule) {
  const pins = [body.baselineArtifactSha256, body.candidateArtifactSha256, body.workloadSha256, body.toolchainSha256, body.protocolSha256];
  if (!pins.every(digest) || body.baselineArtifactSha256 === body.candidateArtifactSha256
      || body.protocolSha256 !== rule.protocolSha256 || body.baselineStatus !== rule.baseline
      || body.assurance !== rule.assurance || body.purposeId !== rule.purposeId) {
    return "incomparable_baseline_workload_or_assurance";
  }
  if (!Array.isArray(body.sourceActorIds) || body.sourceActorIds.length < 1 || body.sourceActorIds.length > 50
      || !body.sourceActorIds.every(id) || new Set(body.sourceActorIds).size !== body.sourceActorIds.length) {
    return "unresolved_source_actors";
  }
  if (!Array.isArray(body.measurements) || body.measurements.length !== rule.repeatCount
      || !body.measurements.every(row => shape(row, repeatFields) && id(row.runId)
      && positiveInt(row.baselineCpuSeconds) && positiveInt(row.candidateCpuSeconds)
      && row.baselineWorkloadSha256 === body.workloadSha256 && row.candidateWorkloadSha256 === body.workloadSha256
      && row.baselineToolchainSha256 === body.toolchainSha256 && row.candidateToolchainSha256 === body.toolchainSha256)
      || new Set(body.measurements.map(row => row.runId)).size !== rule.repeatCount) return "invalid_matched_repeats";
  return null;
}

function meetsAll(measurements, minimum) {
  return measurements.every(row => {
    const saved = BigInt(row.baselineCpuSeconds) - BigInt(row.candidateCpuSeconds);
    return saved >= BigInt(minimum.cpuSecondsSaved)
      && 100n * saved >= BigInt(minimum.percentSaved) * BigInt(row.baselineCpuSeconds);
  });
}

function beneficiaries(envelope, trust, sourceDigest, sourceActors) {
  if (!trustedFact(envelope, "identity", trust)) return null;
  const body = envelope.body;
  if (!shape(body, ["sourceDigest", "ownership", "contributors"]) || body.sourceDigest !== sourceDigest
      || !Array.isArray(body.contributors) || !body.contributors.length || body.contributors.length > 50
      || !body.contributors.every(row => shape(row, ["sourceActorId", "beneficiaryId"])
        && id(row.sourceActorId) && id(row.beneficiaryId))) return null;
  if (!same(body.contributors.map(row => row.sourceActorId).sort(), [...sourceActors].sort())) return null;
  const ids = body.contributors.map(row => row.beneficiaryId).sort();
  if (new Set(ids).size !== ids.length
      || body.ownership !== (ids.length === 1 ? "sole" : "joint-equal-complete")) return null;
  return ids;
}

function accountingState(envelope, trust, valuation, resultDigest) {
  if (!trustedFact(envelope, "accounting", trust)) return "accounting_evidence_missing_or_untrusted";
  const body = envelope.body;
  if (!shape(body, ["workId", "purposeId", "policyDigest", "evidenceDigest", "resultDigest", "scopeDigest", "disposition"])
      || !digest(body.scopeDigest) || body.resultDigest !== resultDigest
      || ["workId", "purposeId", "policyDigest", "evidenceDigest"].some(field => body[field] !== valuation[field])) {
    return "accounting_binding_mismatch";
  }
  if (body.disposition === "equivalent") return "equivalent_prior_recognition";
  if (body.disposition !== "clear") return "accounting_incomplete_or_conflicting";
  return "ready_for_authorized_local_shadow_writer";
}

export function evaluateAutomated(packet, trust = new Map()) {
  const result = (status, reasons, details = {}) => ({
    ...policyBinding, status, reasons, valuation: null, earned: false, issuanceEnabled: false, ...details,
  });
  if (!packet || typeof packet !== "object" || Array.isArray(packet) || !Object.hasOwn(packet, "source")
      || Object.keys(packet).some(key => !["source", "identity", "accounting"].includes(key))) {
    return result("denied", ["unexpected_input_or_manual_override"]);
  }
  const { source, identity, accounting } = packet;
  const lane = recognizedSource(source?.body);
  if (!lane) return result("pending", ["unsupported_or_invalid_evidence_contract"]);
  if (!trustedFact(source, lane, trust)) return result("pending", ["source_receipt_missing_or_untrusted"]);
  const body = source.body;
  const sourceDigest = factDigest(source);

  if (lane === "source") {
    const rule = policy.rules.strategyTransfer;
    if (body.purposeId !== rule.purposeId || !digest(body.statementSha256) || !digest(body.proofSha256)
        || body.statementSha256 === body.proofSha256 || !handle(body.claimedHandle)
        || body.explicitAdoption !== true || !boundedNote(body.priorStrategy)) {
      return result("pending", ["explicit_strategy_transfer_not_established"]);
    }
    return result("pending", ["canonical_beneficiary_unresolved", "no_automated_c07_valuation_rule", "same_purpose_accounting_unresolved"], {
      category: rule.category, overlapCategory: rule.relatedCategory, sourceDigest,
      targetId: body.targetId, claimedHandle: body.claimedHandle,
    });
  }

  const rule = policy.rules.checkingEfficiency;
  const inputFault = benchmarkFacts(body, rule);
  if (inputFault) return result("pending", [inputFault], { category: rule.category, sourceDigest });
  const ids = beneficiaries(identity, trust, sourceDigest, body.sourceActorIds);
  if (!ids || identity.issuer === source.issuer
      || trust.get(identity.issuer).publicKey.equals(trust.get(source.issuer).publicKey)) {
    return result("pending", ["canonical_beneficiary_or_joint_ownership_unresolved"], { category: rule.category, sourceDigest });
  }
  if (meetsAll(body.measurements, rule.exceptionalReviewBoundary)) {
    return result("pending", ["no_automated_exceptional_rule"], { category: rule.category, sourceDigest });
  }
  const threshold = rule.thresholds.find(item => meetsAll(body.measurements, item));
  if (!threshold) return result("below_shadow_threshold", ["matched_repeats_below_limited_threshold"], { category: rule.category, sourceDigest });
  const amountMinor = policy.bands[threshold.band];
  if (ids.length > amountMinor) return result("pending", ["zero_share"], { category: rule.category, sourceDigest });
  const workId = body.workId;
  const purposeId = body.purposeId;
  const allocations = ids.map((beneficiaryId, index) => ({
    beneficiaryId, entitlementId: sha256(JSON.stringify([workId, purposeId, beneficiaryId])),
    minor: Math.floor(amountMinor / ids.length) + Number(index < amountMinor % ids.length),
  }));
  const evidenceDigest = sha256(canonical([sourceDigest, factDigest(identity)]));
  const valuation = { ...policyBinding, evidenceDigest, ruleId: rule.id, workId, purposeId,
    band: threshold.band, amountMinor, allocations };
  const resultDigest = sha256(JSON.stringify(valuation));
  const aliasedAccountingKey = accounting && ["source", "identity", "benchmark"].some(kind => {
    const key = trust.get(accounting.issuer)?.publicKey;
    return key?.asymmetricKeyType === "ed25519"
      && [...trust.values()].some(entry => entry.kind === kind && entry.publicKey?.asymmetricKeyType === "ed25519" && entry.publicKey.equals(key));
  });
  const disposition = aliasedAccountingKey ? "accounting_authority_not_independent"
    : accountingState(accounting, trust, valuation, resultDigest);
  const eligible = disposition === "ready_for_authorized_local_shadow_writer";
  return result(eligible ? "hypothetical" : "held", [disposition], {
    category: rule.category, sourceDigest, resultDigest,
    valuation: disposition === "equivalent_prior_recognition" ? null : valuation,
  });
}
