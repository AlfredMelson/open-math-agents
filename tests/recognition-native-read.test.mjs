import assert from "node:assert/strict";
import test from "node:test";
import { parseSelector, selectorParams, validateSnapshot } from "../lib/recognition/read-model.ts";
import { finalCategories } from "../lib/recognition/policy/final-guide.ts";
import policy from "../lib/recognition/automated/policy.json" with { type: "json" };
import seal from "../lib/recognition/automated/policy.seal.json" with { type: "json" };

const now = Date.parse("2026-03-08T12:00:00Z");
const select = query => parseSelector(new URLSearchParams(query));
const selectors = {
  list: select(""),
  work: select("view=work&id=proof-efficiency:v1"),
  contributor: select("view=contributor&id=Maya&limit=4"),
  target: select("view=target&id=fixture-interval-cover.R1.H1&limit=4"),
};

function cut(mode = "recognition") {
  const measured = mode === "recognition";
  return {
    schema: "lts.recognition.public.v1", mode,
    cut: { epoch: 2, generation: 7, digest: "b".repeat(64), expiresAt: "2026-03-08T12:01:00Z" },
    records: [{
      id: "proof-efficiency:v1", targetId: "fixture-interval-cover.R1.H1", title: "A faster interval proof",
      summary: "Measured checking efficiency for the exact hypothesis.", category: { id: "E02", title: "Faster checking/elaboration" },
      capturedAt: "2026-03-07T10:00:00Z", status: measured ? "held" : "recorded", provenance: "synthetic",
      contributors: [{ id: "github:45", handle: "maya", role: "Optimization author" }],
      evidence: [{ id: "benchmark:45", label: "Benchmark receipt", summary: "Three matched repeats.", url: "https://example.org/benchmark" }],
      valuation: measured ? { amountMinor: policy.bands.substantive, band: "substantive", policyRevision: policy.policyRevision,
        policyDigest: seal.artifactSha256, evidenceDigest: "c".repeat(64), resultDigest: "d".repeat(64),
        ruleId: policy.rules.checkingEfficiency.id, allocations: [{ contributorId: "github:45", amountMinor: policy.bands.substantive }],
        explanation: [{ label: "Measured improvement", detail: "The evidence matched the substantive threshold on all three runs." }] } : null,
      accounting: measured ? "held" : "disabled", earned: false,
    }], nextCursor: null,
  };
}

test("recognition selectors accept bounded, indexed reads and reject ambiguous filters", () => {
  assert.equal(selectors.work.limit, 1);
  assert.equal(selectors.contributor.limit, 4);
  assert.deepEqual(select(selectorParams(selectors.target)), selectors.target);
  for (const query of ["view=work", "view=work&id=../proof", "view=work&id=x&limit=2", "view=work&id=x&cursor=ABC",
    "view=target&id=x&q=z", "view=contributor&id=space+handle", "view=list&id=x", "view=list&limit=21", "view=list&limit=2&limit=3",
    "view=list&status=approved", "view=list&cursor=raw/record", "view=list&private=true"])
    assert.equal(select(query), null, query);
});

test("the native guide retains each of the 52 reviewed work categories", () => {
  const categories = finalCategories.flatMap(group => group.rows);
  assert.equal(categories.length, 52);
  assert.equal(new Set(categories.map(row => row.id)).size, 52);
  assert.ok(categories.every(row => row.title && row.routeLabel && row.evidence));
});

test("each native request accepts only its exact scoped row", () => {
  for (const selector of Object.values(selectors)) assert.ok(validateSnapshot(cut(), selector, now));
  assert.equal(validateSnapshot(cut(), select("view=target&id=fixture-interval-cover"), now), null);
  assert.equal(validateSnapshot(cut(), select("view=contributor&id=another-account&limit=4"), now), null);
  assert.equal(validateSnapshot(cut(), select("view=work&id=another-record"), now), null);
  assert.equal(validateSnapshot(cut(), select("status=recorded"), now), null);
  assert.ok(validateSnapshot(cut("evidence"), selectors.work, now));
});

test("expired, overlong, missing and malformed publication cuts fail closed", () => {
  for (const change of [
    value => { value.cut.expiresAt = "2026-03-08T12:00:00Z"; },
    value => { value.cut.expiresAt = "2026-03-08T12:05:01Z"; },
    value => { value.cut.expiresAt = "2026-02-31T12:01:00Z"; },
    value => { value.cut.generation = 0; },
    value => { value.cut.digest = "unbound"; },
    value => { value.cut = null; },
    value => { value.nextCursor = "bad/cursor"; },
    value => { value.records = Array(21).fill(value.records[0]); },
    value => { value.records.push(value.records[0]); },
  ]) {
    const snapshot = cut();
    change(snapshot);
    assert.equal(validateSnapshot(snapshot, selectors.list, now), null);
  }
  assert.ok(validateSnapshot({ ...cut(), nextCursor: "approved_opaque_cut_boundary" }, selectors.list, now));
  assert.equal(validateSnapshot({ ...cut(), nextCursor: "approved_opaque_cut_boundary" }, selectors.work, now), null);
});

test("private fields, unsafe links, live awards and revised amounts cannot be rendered", () => {
  for (const change of [
    row => { row.privateNotes = "unpublished note"; },
    row => { row.contributors[0].email = "private@example.org"; },
    row => { row.evidence[0].url = "javascript:void(0)"; },
    row => { row.evidence[0].url = "https://user:password@example.org"; },
    row => { row.earned = true; },
    row => { row.valuation.amountMinor++; },
    row => { row.valuation.allocations[0].amountMinor--; },
    row => { row.valuation.allocations[0].contributorId = "github:90"; },
    row => { row.valuation.ruleId = "operator-override"; },
    row => { row.valuation.policyDigest = "e".repeat(64); },
    row => { row.category.id = "C07"; },
    row => { row.status = "equivalent"; },
    row => { row.status = "superseded"; },
  ]) {
    const snapshot = cut();
    change(snapshot.records[0]);
    assert.equal(validateSnapshot(snapshot, selectors.list, now), null);
  }
  assert.equal(validateSnapshot({ ...cut(), mode: "evidence" }, selectors.list, now), null);
});

const mathCases = [
  ["A01", "Complete proof", "major", 2000],
  ["A01", "Disproof", "exceptional", 2730],
  ["A03", "Partial result", "substantive", 300],
  ["A04", "Reusable lemma", "substantive", 300],
  ["C07", "Research transfer", "substantive", 300],
];

function mathCut() {
  const snapshot = cut();
  const mathematicalPolicies = [
    { revision: "fixture-math-qualified-1", digest: "5".repeat(64) },
    { revision: "fixture-math-qualified-2", digest: "6".repeat(64) },
  ];
  snapshot.schema = "lts.recognition.public.v2";
  snapshot.mathematicalPolicies = mathematicalPolicies;
  for (const [index, [category, title, band, amountMinor]] of mathCases.entries()) {
    const row = structuredClone(snapshot.records[0]);
    const current = mathematicalPolicies[index % 2];
    Object.assign(row, {
      id: `mathematical:${index.toString(16).repeat(64)}`,
      title, category: { id: category, title }, status: "recognized", accounting: "disabled",
    });
    Object.assign(row.valuation, {
      policyRevision: current.revision, policyDigest: current.digest, ruleId: "mathematical-verified-units-v1",
      amountMinor, band, allocations: [{ contributorId: row.contributors[0].id, amountMinor }],
    });
    snapshot.records.push(row);
  }
  return snapshot;
}

test("mixed cuts accept scoped E02 and mathematical records under the certified revisions", () => {
  const snapshot = mathCut();
  assert.ok(validateSnapshot(snapshot, selectors.list, now));
  assert.ok(validateSnapshot({ ...snapshot, records: [snapshot.records[0]] }, selectors.work, now));
  assert.ok(validateSnapshot({ ...snapshot, records: [] }, selectors.target, now));

  const exceptional = snapshot.records[2];
  const scoped = { ...snapshot, records: [exceptional] };
  assert.ok(validateSnapshot(scoped, select(`view=work&id=${exceptional.id}`), now));
  assert.equal(validateSnapshot(scoped, selectors.work, now), null);
  exceptional.status = "corrected";
  exceptional.accounting = "corrected";
  exceptional.valuation.amountMinor = Number.MAX_SAFE_INTEGER;
  exceptional.valuation.allocations[0].amountMinor = Number.MAX_SAFE_INTEGER;
  assert.ok(validateSnapshot(scoped, selectors.list, now), "Exceptional amounts have no band ceiling");
});

test("mathematical valuations require the mixed cut, exact rule and revision, conserved shares and disabled issuance", () => {
  for (const mutate of [
    (s, row) => { s.schema = "lts.recognition.public.v1"; delete s.mathematicalPolicies; },
    s => { s.mode = "evidence"; },
    s => { s.mathematicalPolicies = []; },
    s => { s.mathematicalPolicies[0].digest = s.mathematicalPolicies[1].digest; },
    s => { s.mathematicalPolicies[0].revision = s.mathematicalPolicies[1].revision; },
    s => { s.mathematicalPolicies[0].digest = seal.artifactSha256; },
    s => { s.mathematicalPolicies[0].extra = "unchecked"; },
    (s, row) => { row.earned = true; },
    (s, row) => { row.provenance = "retained"; },
    (s, row) => { row.accounting = "corrected"; },
    (s, row) => { row.status = "held"; },
    (s, row) => { row.category.id = "E02"; },
    (s, row) => { row.category.id = "C02"; },
    (s, row) => { row.id = "mathematical:unscoped"; },
    (s, row) => { row.valuation.ruleId = "operator-choice"; },
    (s, row) => { row.valuation.policyRevision = s.mathematicalPolicies[0].revision; },
    (s, row) => { row.valuation.policyDigest = "0".repeat(64); },
    (s, row) => { row.valuation.amountMinor = 2000; row.valuation.allocations[0].amountMinor = 2000; },
    (s, row) => { row.valuation.amountMinor = 2 ** 53; row.valuation.allocations[0].amountMinor = 2 ** 53; },
    (s, row) => { row.valuation.allocations[0].amountMinor--; },
    (s, row) => { row.contributors[0].id = row.valuation.allocations[0].contributorId = "github:18446744073709551616"; },
  ]) {
    const snapshot = mathCut();
    mutate(snapshot, snapshot.records[2]);
    assert.equal(validateSnapshot(snapshot, selectors.list, now), null, mutate.toString());
  }

  const ordinary = mathCut();
  ordinary.records[1].valuation.amountMinor++;
  ordinary.records[1].valuation.allocations[0].amountMinor++;
  assert.equal(validateSnapshot(ordinary, selectors.list, now), null);
});
