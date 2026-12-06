import { factDigest, sha256 } from "../automated/evaluate.mjs";
import { selectEffectivePolicy, trustedTimedFact } from "./policy-clock.mjs";

const sourceKind = "recognition-eligible-event";
const cutKind = "recognition-legacy-transition-cut";
const digest = value => typeof value === "string" && /^[a-f0-9]{64}$/.test(value);
const id = value => typeof value === "string" && /^[a-z0-9][a-z0-9_.:-]{0,159}$/.test(value);
const ordinal = value => Number.isSafeInteger(value) && value > 0;
const shape = (value, fields) => value !== null && typeof value === "object" && !Array.isArray(value)
  && Object.keys(value).length === fields.length && fields.every(field => Object.hasOwn(value, field));
const ordered = (values, limit, valid) => Array.isArray(values) && values.length <= limit
  && values.every((value, index) => valid(value) && (!index || values[index - 1] < value));
const held = reason => ({ status: "held", reason });

function validAllocations(allocations) {
  return Array.isArray(allocations) && allocations.length > 0 && allocations.length <= 64
    && allocations.every((row, index) => shape(row, ["beneficiaryId", "amountMinor"])
      && /^github:[1-9][0-9]{0,19}$/.test(row.beneficiaryId)
      && BigInt(row.beneficiaryId.slice(7)) <= 18446744073709551615n
      && ordinal(row.amountMinor) && (!index || allocations[index - 1].beneficiaryId < row.beneficiaryId))
    && Number.isSafeInteger(allocations.reduce((total, row) => total + row.amountMinor, 0));
}

function validInventory(inventory, routes) {
  return Array.isArray(inventory) && inventory.length <= 64 && inventory.every((row, index) =>
    shape(row, ["effectId", "sourceDigest", "policyDigest", "route", "state", "allocations"])
    && id(row.effectId) && digest(row.sourceDigest) && digest(row.policyDigest) && routes.includes(row.route)
    && (row.state === "earned" || row.state === "outstanding")
    && (row.state === "outstanding" && row.allocations === null || validAllocations(row.allocations))
    && (!index || inventory[index - 1].effectId < row.effectId));
}

/** Classify a claim at the signed transition cut. The result is a shadow intent, never a posting authorization. */
export function resolveLegacyTransition({ source, clock } = {}, config = {}) {
  const { cut, cutDigest, scopeDigest, coverageDigest, routes, scheduleDigest, trust = new Map(), asOf } = config;
  const snapshot = cut?.body;
  if (!ordinal(asOf) || !shape(snapshot, ["scopeDigest", "coverageDigest", "scheduleDigest", "cutOrdinal", "routes", "inventory"])
      || ![cutDigest, scopeDigest, coverageDigest, scheduleDigest].every(digest)
      || snapshot.scopeDigest !== scopeDigest || snapshot.coverageDigest !== coverageDigest
      || snapshot.scheduleDigest !== scheduleDigest || !ordinal(snapshot.cutOrdinal) || snapshot.cutOrdinal > asOf
      || !ordered(routes, 32, id) || !routes.length || !ordered(snapshot.routes, 32, id) || routes.length !== snapshot.routes.length
      || !routes.every((route, index) => route === snapshot.routes[index])
      || !trustedTimedFact(cut, cutKind, trust, asOf) || factDigest(cut) !== cutDigest
      || !validInventory(snapshot.inventory, routes)) {
    return held("legacy_cut_or_coverage_unresolved");
  }

  const claim = source?.body;
  if (!shape(claim, ["effectId", "route", "ordinal", "artifactDigest"])
      || !id(claim.effectId) || !routes.includes(claim.route)
      || !ordinal(claim.ordinal) || claim.ordinal > asOf || !digest(claim.artifactDigest)
      || !trustedTimedFact(source, sourceKind, trust, asOf)
      || trust.get(cut.issuer).publicKey.equals(trust.get(source.issuer).publicKey)) {
    return held("signed_transition_event_unresolved");
  }

  const anchorDigest = factDigest(source);
  const old = snapshot.inventory.find(row => row.effectId === claim.effectId);
  let policyDigest;
  let timeDecision = null;
  let regime;
  let allocations = null;
  if (old) {
    if (old.sourceDigest !== anchorDigest || old.route !== claim.route || claim.ordinal >= snapshot.cutOrdinal) {
      return held("protected_source_mismatch");
    }
    if (old.allocations === null) return held("protected_entitlement_unresolved");
    regime = old.state === "earned" ? "legacy-earned" : "legacy-protected";
    policyDigest = old.policyDigest;
    allocations = old.allocations.map(row => ({ ...row }));
  } else {
    if (claim.ordinal < snapshot.cutOrdinal) return held("pre_cut_admission_unresolved");
    const selection = selectEffectivePolicy({ source, clock }, config);
    if (selection.status !== "selected") return selection;
    if ([clock, config.schedule].some(receipt => trust.get(cut.issuer).publicKey.equals(trust.get(receipt.issuer).publicKey))) {
      return held("transition_authorities_not_independent");
    }
    regime = "prospective";
    policyDigest = selection.policyDigest;
    timeDecision = selection.decisionDigest;
  }

  return { status: "selected", regime, effectId: claim.effectId, policyDigest, allocations, anchorDigest,
    decisionDigest: sha256(JSON.stringify(["lts.recognition-transition-intent.v1", cutDigest,
      anchorDigest, regime, policyDigest, allocations, timeDecision])), earned: false, issuanceEnabled: false };
}
