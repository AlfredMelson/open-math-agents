import assert from "node:assert/strict";
import { generateKeyPairSync } from "node:crypto";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { sha256, signedFact } from "../lib/recognition/automated/evaluate.mjs";
import { mathematicalPurpose, reviewMathematicalCut } from "../lib/recognition/processing/mathematical-effects.mjs";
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

test("equivalent accounting receipts bind the same mathematical handoff in either order", () => {
  const { publicKey, privateKey } = generateKeyPairSync("ed25519");
  const issuer = "fixture:math-cut-authority";
  const workId = `mathematical:${sha256("verified mathematical work")}`;
  const scopeDigest = sha256("independent accounting scope");
  const address = { cutDigest: sha256("complete fixture cut"), targetId: "fixture:math", purposeId: mathematicalPurpose };
  const frontier = signedFact(issuer, "mathematical-shadow-cut", { ...address, members: [[workId, scopeDigest]] }, privateKey);
  const valuation = { amountMinor: 300, evidenceDigest: sha256("same valuation evidence") };
  const base = { workId, scopeDigest, comparison: sha256("same verified incremental scope"),
    authenticated: true, sourceActors: ["github:100"],
    result: { status: "hypothetical", reasons: [], valuation, resultDigest: sha256(JSON.stringify(valuation)) } };
  const rows = ["fixture:accounting-first", "fixture:accounting-second"].map(accountingIssuer => ({ ...base,
    mathematicalBinding: { effectiveOrdinal: 13, decisionWire: JSON.stringify({ route: "partial-result", impactUnits: 2 }),
      accountingIssuer, accountingDigest: sha256(accountingIssuer) } }));
  const review = facts => reviewMathematicalCut(facts, frontier, { issuer, publicKey }, address);
  const forward = review(rows);
  assert.deepEqual(forward, review(rows.toReversed()));
  assert.equal(forward[0].status, "hypothetical");
  assert.equal(forward[0].mathematicalBinding.accountingDigest,
    rows.map(row => row.mathematicalBinding.accountingDigest).sort()[0]);
});
