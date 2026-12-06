import policy from "./automated/policy.json" with { type: "json" };
import seal from "./automated/policy.seal.json" with { type: "json" };

export const statusLabels = {
  recorded: "Evidence recorded",
  pending: "Pending review",
  recognized: "Recognized",
  held: "Accounting held",
  equivalent: "Equivalent prior recognition",
  corrected: "Correction recorded",
  superseded: "Superseded",
} as const;
export const accountingLabels = {
  disabled: "Issuance disabled",
  unresolved: "Accounting unresolved",
  held: "Accounting held",
  equivalent: "Equivalent prior recognition",
  corrected: "Correction recorded",
} as const;

type Status = keyof typeof statusLabels;
type Band = keyof typeof policy.bands;
type MathematicalPolicy = { revision: string; digest: string };
type Valuation = {
  amountMinor: number; band: Band; policyRevision: string; policyDigest: string; evidenceDigest: string;
  resultDigest: string; ruleId: string; allocations: { contributorId: string; amountMinor: number }[];
  explanation: { label: string; detail: string }[];
};
export type RecognitionRecord = {
  id: string; targetId: string; title: string; summary: string; category: { id: string; title: string };
  capturedAt: string; status: Status; provenance: "retained" | "synthetic";
  contributors: { id: string; handle: string; role: string }[];
  evidence: { id: string; label: string; summary: string; url: string | null }[];
  valuation: Valuation | null; accounting: keyof typeof accountingLabels; earned: false;
};
export type Snapshot = ({
  schema: "lts.recognition.public.v1";
} | {
  schema: "lts.recognition.public.v2"; mathematicalPolicies: MathematicalPolicy[];
}) & {
  mode: "evidence" | "recognition";
  cut: { epoch: number; generation: number; digest: string; expiresAt: string };
  records: RecognitionRecord[]; nextCursor: string | null;
};
export type Selector = { view: "list" | "work" | "contributor" | "target"; id?: string; q?: string;
  status?: Status; cursor?: string; limit: number };

const id = /^[A-Za-z0-9][A-Za-z0-9_.:-]{0,159}$/u;
const handle = /^[A-Za-z0-9][A-Za-z0-9-]{0,38}$/u;
const digest = /^[a-f0-9]{64}$/u;
const cursor = /^[A-Za-z0-9_-]{1,1024}$/u;
const mathematicalWork = /^mathematical:[a-f0-9]{64}$/u;
const mathematicalRevision = /^[a-z0-9][a-z0-9.-]{0,100}$/u;
const mathematicalBeneficiary = /^github:[1-9][0-9]{0,19}$/u;
const maxMathematicalBeneficiary = BigInt("18446744073709551615");
const mathematicalRule = "mathematical-verified-units-v1";
const mathematicalCategories = new Set(["A01", "A03", "A04", "C07"]);
const kind = (value: unknown, pattern: RegExp): value is string => typeof value === "string" && pattern.test(value);
const positiveInt = (value: unknown): value is number => typeof value === "number" && Number.isSafeInteger(value) && value > 0;
const text = (value: unknown, max: number): value is string => typeof value === "string" && value.length > 0 && value.length <= max;
const shape = (value: unknown, fields: string): value is Record<string, unknown> => {
  if (!value || typeof value !== "object" || Array.isArray(value)) return false;
  const keys = fields.split(" ");
  return Object.keys(value).length === keys.length && keys.every(key => Object.hasOwn(value, key));
};

function instant(value: unknown): number {
  if (!kind(value, /^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{1,6})?Z$/u)) return NaN;
  const time = Date.parse(value);
  return Number.isFinite(time) && new Date(time).toISOString().slice(0, 19) === value.slice(0, 19) ? time : NaN;
}

function reference(value: unknown) {
  if (value === null) return true;
  if (!text(value, 500)) return false;
  try {
    const url = new URL(value);
    return url.protocol === "https:" && !url.username && !url.password;
  } catch { return false; }
}

export function parseSelector(input: URLSearchParams): Selector | null {
  const allowed = ["view", "id", "q", "status", "cursor", "limit"];
  if (Array.from(input.keys()).some(key => !allowed.includes(key) || input.getAll(key).length !== 1)) return null;
  const view = input.get("view") ?? "list";
  if (view !== "list" && view !== "work" && view !== "contributor" && view !== "target") return null;
  const selected = input.get("id");
  if (view === "list" ? selected !== null : !kind(selected, view === "contributor" ? handle : id)) return null;
  const q = input.get("q")?.trim();
  const status = input.get("status");
  const key = input.get("cursor");
  const limit = input.get("limit") ?? (view === "work" ? "1" : "12");
  if ((input.has("q") && (view !== "list" || (q?.length ?? 0) > 96)) ||
      (status !== null && (view !== "list" || !Object.hasOwn(statusLabels, status))) ||
      (key !== null && (view === "work" || !cursor.test(key))) ||
      !/^(?:[1-9]|1\d|20)$/u.test(limit) || (view === "work" && limit !== "1")) return null;
  return { view, limit: Number(limit), ...(selected && { id: selected }), ...(q && { q }),
    ...(status && { status: status as Status }), ...(key && { cursor: key }) };
}

export function selectorParams(selector: Selector) {
  const query = new URLSearchParams({ view: selector.view, limit: String(selector.limit) });
  for (const key of ["id", "q", "status", "cursor"] as const) {
    const value = selector[key];
    if (value) query.set(key, value);
  }
  return query;
}

function hasValuation(value: unknown, ids: Set<string>, record: Record<string, unknown>, category: string,
  mathematicalPolicies: ReadonlyMap<string, string>) {
  if (value === null) return true;
  if (!shape(value, "amountMinor band policyRevision policyDigest evidenceDigest resultDigest ruleId allocations explanation") ||
      !kind(value.evidenceDigest, digest) || !kind(value.resultDigest, digest) ||
      typeof value.band !== "string" || !Object.hasOwn(policy.bands, value.band) ||
      !positiveInt(value.amountMinor) || !Array.isArray(value.allocations) ||
      value.allocations.length === 0 || value.allocations.length > ids.size ||
      !Array.isArray(value.explanation) || value.explanation.length > 8) return false;

  if (value.ruleId === mathematicalRule) {
    // The authenticated reader supplies the mathematical policy set from this
    // exact reconciled cut. This surface is restricted to synthetic awards.
    const shadowStatus = (record.status === "recognized" && record.accounting === "disabled") ||
      (record.status === "corrected" && record.accounting === "corrected");
    if (!kind(record.id, mathematicalWork) || !mathematicalCategories.has(category) ||
        record.provenance !== "synthetic" || !shadowStatus ||
        [...ids].some(id => !mathematicalBeneficiary.test(id) || BigInt(id.slice(7)) > maxMathematicalBeneficiary) ||
        !kind(value.policyRevision, mathematicalRevision) || !kind(value.policyDigest, digest) ||
        mathematicalPolicies.get(value.policyDigest) !== value.policyRevision) return false;
  } else if (category !== policy.rules.checkingEfficiency.category || value.ruleId !== policy.rules.checkingEfficiency.id ||
      value.policyRevision !== policy.policyRevision || value.policyDigest !== seal.artifactSha256 ||
      kind(record.id, mathematicalWork) || value.band === "exceptional") return false;

  // The reader matches the exact journaled Exceptional amount. The native
  // model enforces the representation and conservation bounds, without a cap.
  if (value.band === "exceptional" ? value.amountMinor <= policy.bands.major
    : value.amountMinor !== policy.bands[value.band as Band]) return false;
  const beneficiaries = new Set<string>();
  let total = 0;
  for (const allocation of value.allocations) {
    if (!shape(allocation, "contributorId amountMinor") || typeof allocation.contributorId !== "string" ||
        !ids.has(allocation.contributorId) || beneficiaries.has(allocation.contributorId) ||
        !positiveInt(allocation.amountMinor) || allocation.amountMinor > value.amountMinor - total) return false;
    beneficiaries.add(allocation.contributorId);
    total += allocation.amountMinor;
  }
  return total === value.amountMinor && value.explanation.every(item => shape(item, "label detail") &&
    text(item.label, 120) && text(item.detail, 800));
}

function recordInScope(value: unknown, selector: Selector, mode: Snapshot["mode"],
  mathematicalPolicies: ReadonlyMap<string, string>): value is RecognitionRecord {
  if (!shape(value, "id targetId title summary category capturedAt status provenance contributors evidence valuation accounting earned") ||
      !kind(value.id, id) || !kind(value.targetId, id) || !text(value.title, 180) || !text(value.summary, 1200) ||
      !shape(value.category, "id title") || !kind(value.category.id, /^[A-F]\d{2}$/u) || !text(value.category.title, 120) ||
      !Number.isFinite(instant(value.capturedAt)) || typeof value.status !== "string" || !Object.hasOwn(statusLabels, value.status) ||
      typeof value.accounting !== "string" || !Object.hasOwn(accountingLabels, value.accounting) ||
      value.earned !== false || (value.provenance !== "retained" && value.provenance !== "synthetic") ||
      !Array.isArray(value.contributors) || value.contributors.length > 20 ||
      !Array.isArray(value.evidence) || value.evidence.length > 16) return false;
  if ((selector.view === "work" && value.id !== selector.id) ||
      (selector.view === "target" && value.targetId !== selector.id) ||
      (selector.status && value.status !== selector.status) ||
      (mode === "evidence" && value.status !== "recorded" && value.status !== "pending") ||
      ((mode === "evidence" || value.status === "recorded" || value.status === "equivalent" || value.status === "superseded") && value.valuation !== null)) return false;
  const ids = new Set<string>();
  let matchesContributor = false;
  for (const person of value.contributors) {
    if (!shape(person, "id handle role") || !kind(person.id, id) || !kind(person.handle, handle) ||
        !text(person.role, 120) || ids.has(person.id)) return false;
    ids.add(person.id);
    if (person.handle.toLowerCase() === selector.id?.toLowerCase()) matchesContributor = true;
  }
  if (selector.view === "contributor" && !matchesContributor) return false;
  const evidenceIds = new Set<string>();
  for (const evidence of value.evidence) {
    if (!shape(evidence, "id label summary url") || !kind(evidence.id, id) || evidenceIds.has(evidence.id) ||
        !text(evidence.label, 140) || !text(evidence.summary, 800) || !reference(evidence.url)) return false;
    evidenceIds.add(evidence.id);
  }
  return hasValuation(value.valuation, ids, value, value.category.id, mathematicalPolicies);
}

export function validateSnapshot(value: unknown, selector: Selector, now: number): Snapshot | null {
  const fields = "schema mode cut records nextCursor";
  const v1 = shape(value, fields) && value.schema === "lts.recognition.public.v1";
  const v2 = shape(value, fields + " mathematicalPolicies") && value.schema === "lts.recognition.public.v2";
  if ((!v1 && !v2) || (value.mode !== "evidence" && value.mode !== "recognition") ||
      !shape(value.cut, "epoch generation digest expiresAt") || !positiveInt(value.cut.epoch) ||
      !positiveInt(value.cut.generation) || !kind(value.cut.digest, digest) ||
      !Array.isArray(value.records) || value.records.length > selector.limit ||
      (value.nextCursor !== null && (!kind(value.nextCursor, cursor) || value.records.length === 0 || selector.view === "work"))) return null;
  const mathematicalPolicies = new Map<string, string>();
  if (v2) {
    if (value.mode !== "recognition" || !Array.isArray(value.mathematicalPolicies) ||
        value.mathematicalPolicies.length < 1 || value.mathematicalPolicies.length > 15) return null;
    const revisions = new Set<string>();
    for (const entry of value.mathematicalPolicies) {
      if (!shape(entry, "revision digest") || !kind(entry.revision, mathematicalRevision) || !kind(entry.digest, digest) ||
          entry.digest === seal.artifactSha256 || mathematicalPolicies.has(entry.digest) || revisions.has(entry.revision)) return null;
      mathematicalPolicies.set(entry.digest, entry.revision);
      revisions.add(entry.revision);
    }
  }
  const expires = instant(value.cut.expiresAt);
  if (!Number.isFinite(expires) || expires <= now || expires > now + 300_000) return null;
  const ids = new Set<string>();
  for (const item of value.records) {
    if (!recordInScope(item, selector, value.mode, mathematicalPolicies) || ids.has(item.id)) return null;
    ids.add(item.id);
  }
  return value as Snapshot;
}
