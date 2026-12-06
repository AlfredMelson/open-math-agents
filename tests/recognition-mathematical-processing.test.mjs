import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { sha256 } from "../lib/recognition/automated/evaluate.mjs";
import { mathematicalLifecycle } from "./fixtures/recognition-mathematical-lifecycle.mjs";

test("verified mathematics survives durable complete-cut review and yields one shadow handoff per achievement", async t => {
  const scratch = await mkdtemp(join(tmpdir(), "lts-mathematical-lifecycle-"));
  t.after(() => rm(scratch, { recursive: true, force: true }));
  const outcome = await mathematicalLifecycle(join(scratch, "receipts.sqlite"));
  assert.equal(outcome.earned, false);
  assert.equal(sha256(outcome.cutWire), outcome.cutDigest);
  const observed = Object.fromEntries(outcome.writes.map(row => {
    const valuation = JSON.parse(row.payload);
    assert.equal(sha256(row.payload), row.digest);
    assert.equal(valuation.workId, row.workId);
    return [row.name, [valuation.policyRevision, valuation.band, valuation.amountMinor]];
  }));
  assert.deepEqual(observed, {
    proof: ["fixture-math-qualified-1", "major", 2000],
    disproof: ["fixture-math-qualified-2", "exceptional", 2730],
    partial: ["fixture-math-qualified-1", "substantive", 300],
    lemma: ["fixture-math-qualified-2", "substantive", 300],
    transfer: ["fixture-math-qualified-2", "substantive", 300],
  });
});

test("the open-outcome cut holds independently confirmed achievement overlap across scoped work", async t => {
  const scratch = await mkdtemp(join(tmpdir(), "lts-open-mathematical-cut-"));
  t.after(() => rm(scratch, { recursive: true, force: true }));
  const outcome = await mathematicalLifecycle(join(scratch, "receipts.sqlite"), {
    openOutcome: true, competingAchievement: true,
  });
  assert.deepEqual(outcome.writes.map(row => row.name).sort(), ["disproof", "lemma", "transfer"]);
  assert.equal(sha256(outcome.achievementsWire), outcome.achievementsDigest);
});
