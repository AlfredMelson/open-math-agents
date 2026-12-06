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
const nativeActors = [
  { id: "github:18446744073709551614", handle: "fixture-verifier", role: "Joint fixture beneficiary" },
  { id: "github:18446744073709551615", handle: "fixture-prover", role: "Joint fixture beneficiary" },
];
const nativeTitles = {
  proof: ["A01", "Complete proof", "Complete proof of the interval claim"],
  disproof: ["A01", "Complete disproof", "Disproof by a verified counterexample"],
  partial: ["A03", "Partial result", "Partial result on the interval claim"],
  lemma: ["A04", "Reusable lemma", "Reusable lemma for the interval hypothesis"],
  transfer: ["C07", "Research transfer", "Research transfer into the interval proof"],
};

export async function mathematicalLifecycle(database, { native = false, openOutcome = false, competingAchievement = false, lateOverlap = false } = {}) {
  const actors = native ? nativeActors.map(actor => actor.id) : ["github:100", "github:200"];
  const fixture = makeQualifiedMathematicalFixture({ openOutcome, editRegistry: registry => {
    if (native) registry.scopes.forEach((scope, index) => {
      scope.targetId = index === 3 ? "fixture-interval-cover.R1.H1" : "fixture-interval-cover";
    });
  } });
  const capturedAt = new Date().toISOString().slice(0, 19) + "Z";
  const comparisonWires = new Map();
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
    const { scope, after: observed } = fixture.cases[name];
    const { targetId, aliases, equivalentStatements } = scope;
    const after = scope.after ?? observed;
    const outcome = { ordinal };
    if (openOutcome && scope.route !== "complete-proof") {
      outcome.statementDigest = sha256(`independently witnessed new fixture statement:${name}`);
    }
    if (alias) Object.assign(outcome, { after: [aliases[2].digest, after[1], after[1]], statementDigest: equivalentStatements[1] });
    const comparison = { ...(alias && { after }),
      ...((competingAchievement || lateOverlap) && name === "partial" && { achievementDigest: sha256("fixture open mathematical achievement:proof") }) };
    const packet = fixture.packet(name, { frontier: { contractDigest: policy.policyDigest }, outcome, comparison });
    const clock = signClock({ scheduleDigest, subjectDigest: factDigest(packet.outcome), anchor: schedule.body.anchor, ordinal });
    const selection = selectEffectivePolicy({ source: packet.outcome, clock }, { schedule, scheduleDigest, trust, asOf });
    const scored = evaluateQualifiedMathematicalOutcome(packet, { ...policy, asOf });
    assert.equal(selection.policyDigest, policy.policyDigest);
    assert.equal(scored.status, "hypothetical", `${name}: ${scored.reason}`);
    const { policyRevision, policyDigest, amountMinor, band, evidenceDigest } = scored.valuation;
    const workId = scored.effectId, purposeId = mathematicalPurpose;
    const decisionWire = JSON.stringify({ schema: "lts.mathematical-valuation-decision.v1",
      targetId, workId, purposeId, policyDigest, policyRevision, registryDigest: sha256(policy.comparisonRegistryBytes),
      scopeDigest: scored.scopeDigest, route: scored.route, ordinal, impactUnits: scored.impactUnits,
      comparisonDigest: scored.comparisonDigest, selectionDigest: selection.decisionDigest, scoreEvidenceDigest: evidenceDigest });
    const comparisonWire = JSON.stringify(["lts.mathematical-normalized-comparison.v1",
      scored.scopeDigest, scored.route, scored.relation, scope.before, after,
      ...(openOutcome ? [scored.achievementDigest] : [])]);
    assert.equal(sha256(comparisonWire), scored.comparisonDigest);
    const decisionDigest = sha256(decisionWire);
    comparisonWires.set(decisionDigest, comparisonWire);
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
  const primary = (lateOverlap ? [requested[2]] : [requested[1], requested[3], requested[2], requested[4], requested[0]])
    .map(args => observation(...args));
  const events = lateOverlap ? primary : [...primary, observation("proof", previous, 16, true)];
  const pages = [];
  for (let index = 0; index < events.length; index += 3) {
    const records = events.slice(index, index + 3);
    pages.push({ first: index + 1, count: records.length, handle: prepareProcessingPage(records) });
  }
  const manifest = { stream: "fixture:math-evaluation", generation: "fixture:math-cut", lane: "prospective",
    first: 1, last: events.length, pages: pages.map(({ first, count, handle }) => [first, count, handle.digest]) };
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
    const members = [...new Map(events.filter(row => row.evidence.targetId === targetId).map(row => {
      const covered = row.evidence.accounting.body;
      return [covered.workId, covered.scopeDigest];
    })).entries()].toSorted(([left], [right]) => left.localeCompare(right));
    assert.deepEqual(members.find(([id]) => id === workId), [workId, scopeDigest]);
    const frontier = signedFact(custodyId, "mathematical-shadow-cut", {
      cutDigest: review.cutDigest, ...address, members, ...frontierOverride,
    }, custody.privateKey);
    const cut = processor.reviewTarget({ ...address, frontier, permit: signReviewPermit(budgetId, review, capacity.privateKey) });
    return { ...cut, decisions: cut.decisions.filter(decision => decision.workId === workId) };
  }
  try {
    assert.equal(evaluate(events[0]).state, "cut-incomplete");
    for (const { first, count, handle } of pages) {
      const request = { stream: manifest.stream, generation: manifest.generation, first };
      const permit = () => signProcessingPermit(budgetId, processor.permitBinding(request, expiry()), capacity.privateKey);
      const captured = await processor.processDeferredPage({ ...request, permit: permit() }, async () => handle);
      assert.equal(captured.captured, count);
      assert.ok(captured.decisions.every(row => row.valuation === null && row.resultDigest === null && row.earned === false));
      const replay = await processor.processDeferredPage({ ...request, permit: permit() }, async () => handle);
      assert.equal(replay.state, "replay");
      assert.deepEqual(replay.decisions, captured.decisions);
      if (first + count <= events.length) assert.equal(evaluate(events[0]).state, "cut-incomplete");
    }

    const first = primary.map(record => evaluate(record));
    assert.ok(first.every(result => result.state === "complete" && result.decisions.length === 1));
    assert.equal(evaluate(events[0], { cutDigest: sha256("superseded cut") }).decisions[0].valuation, null);
    processor.close();
    processor = open();
    const restarted = primary.map(record => evaluate(record));
    const reviewed = restarted.map(result => result.decisions[0]);
    assert.deepEqual(reviewed, first.map(result => result.decisions[0]));
    assert.equal(new Set(reviewed.map(row => row.workId)).size, primary.length);
    const decisions = reviewed.filter(row => row.valuation);
    if (competingAchievement) {
      const disputed = reviewed.filter(row => !row.valuation);
      assert.deepEqual(disputed.map(row => expected.get(row.workId).name).sort(), ["partial", "proof"]);
      assert.ok(disputed.every(row => row.reasons[0] === "verified_achievement_has_competing_scopes"));
    } else assert.equal(decisions.length, primary.length);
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
    assert.ok(primary.every(record => {
      const row = evaluate(record).decisions[0];
      return row.valuation === null && !row.mathematicalBinding;
    }), "persisted arithmetic cannot outlive independent calibration authorization");
    const sourceCutDigest = restarted[0].cutDigest;
    const cutWire = JSON.stringify({ schema: "lts.mathematical-accounting-cut.v1", sourceCutDigest,
      entries: decisions.toSorted((a, b) => a.workId.localeCompare(b.workId)).map(row => ({
        decision: row.mathematicalBinding.decisionWire, identityDigest: row.mathematicalBinding.identityDigest,
        accountingScopeDigest: row.mathematicalBinding.scopeDigest, beneficiaries: actors,
      })) });
    const records = native ? decisions.map(row => {
      const { valuation, mathematicalBinding } = row;
      const decision = JSON.parse(mathematicalBinding.decisionWire);
      const [id, label, title] = nativeTitles[expected.get(row.workId).name];
      return {
        id: row.workId, targetId: row.targetId, title,
        summary: "Synthetic evidence exercises independently verified mathematical valuation in the shadow journal.",
        category: { id, title: label }, capturedAt, status: "recognized", provenance: "synthetic",
        contributors: nativeActors,
        evidence: [
          { id: "verified-scope", label: "Verified mathematical comparison", summary: "The test verifier binds the exact outcome to the approved comparison domain.", url: null },
          { id: "effective-policy", label: "Effective policy", summary: "A separate clock receipt establishes the policy window that applies to this outcome.", url: null },
        ],
        valuation: { amountMinor: valuation.amountMinor, band: valuation.band, policyRevision: valuation.policyRevision,
          policyDigest: valuation.policyDigest, evidenceDigest: valuation.evidenceDigest, ruleId: valuation.ruleId,
          resultDigest: row.resultDigest, allocations: valuation.allocations.map(item => ({
            contributorId: item.beneficiaryId, amountMinor: item.minor,
          })), explanation: [
            { label: "New mathematical value", detail: `${decision.impactUnits} newly verified comparison units.` },
            { label: "Policy revision", detail: `The signed outcome uses ${valuation.policyRevision}.` },
            { label: "Point status", detail: "The reconciled shadow movement is hypothetical. Earned Contribution Points remain zero for this record." },
          ] },
        accounting: "disabled", earned: false,
      };
    }) : undefined;
    const cutDigest = sha256(cutWire);
    const achievementsWire = openOutcome ? JSON.stringify({
      schema: "lts.mathematical-achievement-cut.v1", cutDigest,
      entries: decisions.map(({ mathematicalBinding }) =>
        [mathematicalBinding.decisionDigest, mathematicalBinding.achievementDigest,
          comparisonWires.get(mathematicalBinding.decisionDigest)]).sort(([a], [b]) => a.localeCompare(b)),
    }) : null;
    return {
      actorIds: actors, ...(native && { records }),
      ...(achievementsWire && { achievementsWire, achievementsDigest: sha256(achievementsWire) }),
      policies: [previous, next].map(policy => [policy.contractBytes.toString("utf8"), factDigest(policy.calibrationApproval)]),
      cutWire, cutDigest,
      writes: decisions.map(row => ({ payload: JSON.stringify(row.valuation), digest: row.resultDigest, workId: row.workId,
        binding: row.mathematicalBinding, comparisonWire: comparisonWires.get(row.mathematicalBinding.decisionDigest),
        name: expected.get(row.workId).name, amountMinor: row.valuation.amountMinor })),
      earned: false,
    };
  } finally {
    processor.close();
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [database, mode] = process.argv.slice(2);
  if (!database) throw new Error("Pass an isolated fixture receipt store path");
  console.log(JSON.stringify(await mathematicalLifecycle(database, {
    native: mode === "--native-v2" || mode === "--native",
    openOutcome: ["--native", "--open", "--late-overlap"].includes(mode), lateOverlap: mode === "--late-overlap",
  })));
}
