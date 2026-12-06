import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";

const docs = name => JSON.parse(readFileSync(new URL(`../docs/contribution-points/${name}`, import.meta.url), "utf8"));
const definitions = docs("unified-routing.json");
const coverage = docs("implementation-coverage.json");

test("the supplemental implementation register accounts for all 52 frozen types and preserves the qualification boundary", () => {
  assert.equal(coverage.earnedPointsEnabled, false);
  assert.equal(coverage.stageScope, "supplemental_contribution_points_only");
  const rows = coverage.categories;
  assert.equal(rows.length, 52);
  assert.equal(new Set(rows.map(row => row.id)).size, 52);
  assert.deepEqual(rows.map(row => row.id), definitions.categories.map(row => row.id));

  const stages = ["valuation", "durableProcessing", "strictAccounting", "nativePublication"];
  const completeShadow = ["A01", "A03", "A04", "C07", "E02"];
  for (const stage of stages) {
    assert.deepEqual(rows.filter(row => row[stage] === "shadow_exercised").map(row => row.id), completeShadow);
    assert.deepEqual(rows.filter(row => row[stage] === "shared_family").map(row => row.id), ["A06", "C02"]);
    assert.ok(rows.every(row => Object.hasOwn(row, stage)));
  }
  assert.equal(rows.find(row => row.id === "E01").nativePublication, "synthetic_pending_record");
  assert.deepEqual(rows.filter(row => row.realEvidence === "retained_evidence_only").map(row => row.id), ["A01", "C02", "C07", "E01"]);
  assert.deepEqual(rows.filter(row => row.realEvidence === "retained_candidate_only").map(row => row.id), ["A02"]);
  assert.ok(rows.every(row => ["retained_evidence_only", "retained_candidate_only", "unqualified"].includes(row.realEvidence)));
});
