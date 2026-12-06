import assert from "node:assert/strict";
import { generateKeyPairSync } from "node:crypto";
import { pathToFileURL } from "node:url";
import { evaluateQualifiedMathematicalOutcome } from "../../lib/recognition/implementation/mathematical-valuation.mjs";
import { selectEffectivePolicy } from "../../lib/recognition/implementation/policy-clock.mjs";
import { factDigest, sha256, signedFact } from "../../lib/recognition/automated/evaluate.mjs";
import { mathematicalPurpose } from "../../lib/recognition/processing/mathematical-effects.mjs";
import { RecognitionProcessor, prepareProcessingPage, signProcessingPermit, signReviewPermit }
  from "../../lib/recognition/processing/processor.mjs";
import { makeQualifiedMathematicalFixture } from "./recognition-mathematical-cases.mjs";

const digest = value => sha256(JSON.stringify(value));
const actors = ["github:100", "github:200"];

export async function mathematicalLifecycle(database) {
  const fixture = makeQualifiedMathematicalFixture();
  const previous = fixture.config;
  const nextContract = JSON.parse(previous.contractBytes);
  nextContract.revision = "fixture-math-qualified-2";
  for (const rule of nextContract.rules) {
    rule.exceptionalFrom = 4;
    rule.exceptionalRateMinor = 730;
    rule.thresholds = rule.thresholds.filter(row => row.minimum < rule.exceptionalFrom);
  }
  const nextBytes = Buffer.from(JSON.stringify(nextContract));
  const nextDigest = sha256(nextBytes);
  const next = { ...previous, contractBytes: nextBytes, policyDigest: nextDigest,
    calibrationApproval: fixture.sign(0, { ...previous.calibrationApproval.body,
      contractDigest: nextDigest, activationOrdinal: 20 }) };
  const asOf = 26;
  const trust = new Map(previous.trust);
  function authority(issuer, kind) {
    const { publicKey, privateKey } = generateKeyPairSync("ed25519");
    trust.set(issuer, { kind, publicKey, validFrom: 1, validThrough: 30, revokedAt: null });
    return body => signedFact(issuer, kind, body, privateKey);
  }
  const signSchedule = authority("fixture:math-schedule", "recognition-policy-schedule");
  const signClock = authority("fixture:math-clock", "recognition-effective-time");
  const signIdentity = authority("fixture:math-identity", "mathematical-identity");
  const signAccounting = authority("fixture:math-accounting", "accounting");
  const schedule = signSchedule({ anchor: "verified-mathematical-effect", intervals: [
    { startsAt: 12, endsBefore: 20, policyDigest: previous.policyDigest },
    { startsAt: 20, endsBefore: 30, policyDigest: nextDigest },
  ] });
  const scheduleDigest = factDigest(schedule);
  const policies = new Map([previous, next].map(rule => [rule.policyDigest, rule]));
  const mathematical = { asOf, schedule, scheduleDigest, policies };
  const requested = [
    ["proof", previous, 13], ["disproof", next, 20], ["partial", previous, 19],
    ["lemma", next, 21], ["transfer", next, 22],
  ];
  const expected = new Map();

  function observation(name, policy, ordinal, alias = false) {
    const { scope } = fixture.cases[name];
    const { targetId, after, aliases, equivalentStatements } = scope;
    const packet = fixture.packet(name, { frontier: { contractDigest: policy.policyDigest },
      outcome: alias ? { ordinal, after: [aliases[2].digest, after[1], after[1]], statementDigest: equivalentStatements[1] }
        : { ordinal } });
    const clock = signClock({ scheduleDigest, subjectDigest: factDigest(packet.outcome), anchor: schedule.body.anchor, ordinal });
    const selection = selectEffectivePolicy({ source: packet.outcome, clock }, { schedule, scheduleDigest, trust, asOf });
    const scored = evaluateQualifiedMathematicalOutcome(packet, { ...policy, asOf });
    assert.equal(selection.policyDigest, policy.policyDigest);
    assert.equal(scored.status, "hypothetical");
    const { policyRevision, policyDigest, amountMinor, band, evidenceDigest } = scored.valuation;
    const workId = scored.effectId, purposeId = mathematicalPurpose;
    const decisionWire = JSON.stringify({ schema: "lts.mathematical-valuation-decision.v1",
      targetId, workId, purposeId, policyDigest, policyRevision, registryDigest: sha256(policy.comparisonRegistryBytes),
      scopeDigest: scored.scopeDigest, route: scored.route, ordinal, impactUnits: scored.impactUnits,
      comparisonDigest: scored.comparisonDigest, selectionDigest: selection.decisionDigest, scoreEvidenceDigest: evidenceDigest });
    const decisionDigest = sha256(decisionWire);
    const identity = signIdentity({ decisionDigest, ownership: "joint-equal-complete", beneficiaries: actors.toReversed() });
    const identityDigest = factDigest(identity);
    const bindEvidence = digest([decisionDigest, identityDigest]);
    const allocation = actors.map((beneficiaryId, index) => ({
      beneficiaryId, entitlementId: digest([workId, purposeId, beneficiaryId]),
      minor: Math.floor(amountMinor / actors.length) + Number(index < amountMinor % actors.length),
    }));
    const valuation = { policyId: "lts-mathematical-valuation", policyRevision, policyDigest,
      evidenceDigest: bindEvidence, ruleId: "mathematical-verified-units-v1", workId, purposeId,
      band, amountMinor, allocations: allocation };
    const scopeDigest = sha256(`fixture accounting coverage for ${workId}`);
    const accounting = signAccounting({ workId, purposeId, policyDigest, evidenceDigest: bindEvidence,
      resultDigest: digest(valuation), scopeDigest, disposition: "clear" });
    if (!expected.has(workId)) expected.set(workId, { name, policyRevision, band, amountMinor });
    const evidence = { targetId, ...packet, clock, identity, accounting };
    return { kind: "mathematical", revision: "v1", locator: `fixture:math-${name}${alias ? "-alias" : ""}`, evidence };
  }
  // The retired-policy partial proof arrives after two newer-policy records.
  const events = [requested[1], requested[3], requested[2], requested[4], requested[0]].map(args => observation(...args));
  events.push(observation("proof", previous, 16, true));
  const pages = [prepareProcessingPage(events.slice(0, 3)), prepareProcessingPage(events.slice(3))];
  const manifest = { stream: "fixture:math-evaluation", generation: "fixture:math-cut", lane: "prospective",
    first: 1, last: 6, pages: [[1, 3, pages[0].digest], [4, 3, pages[1].digest]] };
  const capacity = generateKeyPairSync("ed25519");
  const custody = generateKeyPairSync("ed25519");
  const custodyId = "fixture:math-cut-authority";
  const budgetId = "fixture:math-local-budget";
  const options = { manifests: [manifest], evaluationTrust: trust, mathematical,
    effectAuthority: { issuer: custodyId, publicKey: custody.publicKey },
    capacity: { issuer: budgetId, publicKey: capacity.publicKey, observe: () => true } };
  const expiry = () => ({ reservation: "fixture:mathematical-isolated", expiresAtMs: Date.now() + 10_000 });
  const open = () => new RecognitionProcessor(database, options);
  let processor = open();
  function evaluate(record, frontierOverride) {
    const { targetId, accounting } = record.evidence;
    const { workId, scopeDigest } = accounting.body;
    const address = { targetId, purposeId: mathematicalPurpose };
    const review = processor.reviewBinding(address, expiry());
    const frontier = signedFact(custodyId, "mathematical-shadow-cut", {
      cutDigest: review.cutDigest, ...address, members: [[workId, scopeDigest]], ...frontierOverride,
    }, custody.privateKey);
    return processor.reviewTarget({ ...address, frontier, permit: signReviewPermit(budgetId, review, capacity.privateKey) });
  }
  try {
    assert.equal(evaluate(events[0]).state, "cut-incomplete");
    for (const [index, page] of pages.entries()) {
      const request = { stream: manifest.stream, generation: manifest.generation, first: 1 + index * 3 };
      const permit = () => signProcessingPermit(budgetId, processor.permitBinding(request, expiry()), capacity.privateKey);
      const captured = await processor.processDeferredPage({ ...request, permit: permit() }, async () => page);
      assert.equal(captured.captured, 3);
      assert.ok(captured.decisions.every(row => row.valuation === null && row.resultDigest === null && row.earned === false));
      const replay = await processor.processDeferredPage({ ...request, permit: permit() }, async () => page);
      assert.equal(replay.state, "replay");
      assert.deepEqual(replay.decisions, captured.decisions);
      if (index === 0) assert.equal(evaluate(events[0]).state, "cut-incomplete");
    }

    const first = events.slice(0, 5).map(record => evaluate(record));
    assert.ok(first.every(result => result.state === "complete" && result.decisions.length === 1));
    assert.equal(evaluate(events[0], { cutDigest: sha256("superseded cut") }).decisions[0].valuation, null);
    processor.close();
    processor = open();
    const restarted = events.slice(0, 5).map(record => evaluate(record));
    const decisions = restarted.map(result => result.decisions[0]);
    assert.deepEqual(decisions, first.map(result => result.decisions[0]));
    assert.equal(new Set(decisions.map(row => row.workId)).size, 5);
    for (const row of decisions) {
      const anticipated = expected.get(row.workId);
      assert.equal(row.status, "hypothetical");
      assert.equal(row.valuation.amountMinor, anticipated.amountMinor);
      assert.equal(row.valuation.policyRevision, anticipated.policyRevision);
      assert.equal(row.valuation.band, anticipated.band);
      if (anticipated.name === "proof") assert.equal(row.mathematicalBinding.effectiveOrdinal, 13);
      assert.equal(row.valuation.allocations.reduce((sum, allocation) => sum + allocation.minor, 0), anticipated.amountMinor);
      assert.equal(row.earned, false);
    }
    processor.close();
    processor = new RecognitionProcessor(database, { ...options, mathematical: null });
    assert.ok(events.slice(0, 5).every(record => {
      const row = evaluate(record).decisions[0];
      return row.valuation === null && !row.mathematicalBinding;
    }), "persisted arithmetic cannot outlive independent calibration authorization");
    const sourceCutDigest = restarted[0].cutDigest;
    const cutWire = JSON.stringify({ schema: "lts.mathematical-accounting-cut.v1", sourceCutDigest,
      entries: decisions.toSorted((a, b) => a.workId.localeCompare(b.workId)).map(row => ({
        decision: row.mathematicalBinding.decisionWire, identityDigest: row.mathematicalBinding.identityDigest,
        accountingScopeDigest: row.mathematicalBinding.scopeDigest, beneficiaries: actors,
      })) });
    return {
      actorIds: actors,
      policies: [previous, next].map(policy => [policy.contractBytes.toString("utf8"), factDigest(policy.calibrationApproval)]),
      cutWire, cutDigest: sha256(cutWire),
      writes: decisions.map(row => ({ payload: JSON.stringify(row.valuation), digest: row.resultDigest, workId: row.workId,
        binding: row.mathematicalBinding, name: expected.get(row.workId).name, amountMinor: row.valuation.amountMinor })),
      earned: false,
    };
  } finally {
    processor.close();
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [database] = process.argv.slice(2);
  if (!database) throw new Error("Pass an isolated fixture receipt store path");
  console.log(JSON.stringify(await mathematicalLifecycle(database)));
}
