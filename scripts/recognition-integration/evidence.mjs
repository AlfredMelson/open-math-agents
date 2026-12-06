import { generateKeyPairSync } from "node:crypto";
import { benchmark, benchmarkPacket, attestAccounting, trust } from "../recognition-automated/synthetic.mjs";
import { RecognitionProcessor, prepareProcessingPage, signEffectMapping, signProcessingPermit,
  signReviewPermit } from "../../lib/recognition/processing/processor.mjs";
import { evaluateAutomated, factDigest, sha256 } from "../../lib/recognition/automated/evaluate.mjs";
import policy from "../../lib/recognition/automated/policy.json" with { type: "json" };

const [database] = process.argv.slice(2);
if (!database) throw new Error("Pass an isolated review checkpoint database path");

const actors = [
  { id: "github:18446744073709551614", handle: "fixture-verifier", role: "Joint optimization author" },
  { id: "github:18446744073709551615", handle: "fixture-prover", role: "Joint optimization author" },
];
const [qualifying, held] = [
  { id: "fixture:interval-benchmark-efficiency", target: "fixture-interval-cover", title: "Faster checking for the interval proof" },
  { id: "fixture:held-step-efficiency", target: "fixture-interval-cover.R1.H1", title: "Checking savings for the interval hypothesis" },
];
const cases = [qualifying, held, { id: "fixture:shortened-proof-pending",
  target: "fixture-interval-cover", title: "Shorter proof evidence awaiting valuation" }];
const events = cases.map((item, index) => {
  if (index === 2) {
    return { locator: item.id, revision: "v1", kind: "unsupported",
      evidence: { category: "E01", artifactSha256: sha256("shorter fixture proof"), targetId: item.target } };
  }
  const fact = { ...benchmark(6000, 4800, actors.map(actor => actor.id)),
    workId: item.id, targetId: item.target.toLowerCase(),
    baselineArtifactSha256: sha256(`fixture baseline ${index}`),
    candidateArtifactSha256: sha256(`fixture candidate ${index}`) };
  const packet = benchmarkPacket(fact);
  return { locator: item.id, revision: "v1", kind: "automated", evidence: index === 0 ? attestAccounting(packet) : packet };
});
const prepared = prepareProcessingPage(events);
const manifest = { stream: "fixture:review", generation: "fixture:1", lane: "prospective",
  first: 1, last: events.length, pages: [[1, events.length, prepared.digest]] };
const { publicKey, privateKey } = generateKeyPairSync("ed25519");
const effects = generateKeyPairSync("ed25519");
const effectIssuer = "fixture:effect-authority";
const processor = new RecognitionProcessor(database, { manifests: [manifest], evaluationTrust: trust,
  effectAuthority: { issuer: effectIssuer, publicKey: effects.publicKey },
  capacity: { issuer: "fixture:capacity", publicKey, observe: () => true } });
const request = { stream: manifest.stream, generation: manifest.generation, first: 1 };
const expiry = () => ({ reservation: "fixture:isolated-local", expiresAtMs: Date.now() + 10_000 });
const permit = signProcessingPermit("fixture:capacity", processor.permitBinding(request, expiry()), privateKey);
const result = await processor.processDeferredPage({ ...request, permit }, async () => prepared);
const { workId, targetId, purposeId } = events[0].evidence.source.body;
const address = { targetId, purposeId };
const binding = processor.reviewBinding(address, expiry());
const candidate = evaluateAutomated(events[0].evidence, trust);
const mapping = signEffectMapping(effectIssuer, { cutDigest: binding.cutDigest, ...address, members: [{
  workId, canonicalWorkId: workId, effectId: "fixture:interval-cpu-reduction", resultDigest: candidate.resultDigest,
  scopeDigest: events[0].evidence.accounting.body.scopeDigest,
}] }, effects.privateKey);
const reviewed = processor.reviewTarget({ ...address, effects: mapping,
  permit: signReviewPermit("fixture:capacity", binding, privateKey) });
// The held example displays synthetic arithmetic directly. It supplies no accounting authorization.
const decisions = [reviewed.decisions[0], evaluateAutomated(events[1].evidence, trust), result.decisions[2]];
if (result.state !== "complete" || reviewed.state !== "complete" || result.decisions.some(row => row.valuation) ||
    decisions[0].status !== "hypothetical" || decisions[1].status !== "held" || decisions[2].status !== "pending" || decisions[2].valuation !== null ||
    decisions.some(row => row.earned !== false || row.issuanceEnabled !== false)) {
  throw new Error("The actual processor did not return the expected independent accounting outcomes");
}

const capturedAt = new Date().toISOString().slice(0, 19) + "Z";
const records = decisions.map((decision, index) => {
  const item = cases[index];
  const value = decision.valuation;
  if (!value) {
    return { id: decision.workId, targetId: item.target, title: item.title,
      summary: "A shorter version may have value. The retained evidence supports no supplemental amount.",
      category: { id: decision.category, title: "Meaningfully shorter proof" }, capturedAt, status: "pending",
      provenance: "synthetic", contributors: [], evidence: [], valuation: null, accounting: "unresolved", earned: false };
  }
  const measurements = events[index].evidence.source.body.measurements;
  const seconds = Math.min(...measurements.map(row => row.baselineCpuSeconds - row.candidateCpuSeconds));
  const percent = Math.min(...measurements.map(row => (row.baselineCpuSeconds - row.candidateCpuSeconds) * 100 / row.baselineCpuSeconds));
  const threshold = policy.rules.checkingEfficiency.thresholds.find(item => item.band === value.band);
  const shares = value.allocations.map(item => (item.minor / policy.scale).toFixed(2)).join(" + ");
  return {
    id: value.workId, targetId: item.target, title: item.title,
    summary: index === 0
      ? "An isolated benchmark shows lower checking cost for an equivalent released workload."
      : "An isolated benchmark shows lower checking cost. Independent accounting evidence is still missing.",
    category: { id: "E02", title: "Faster checking/elaboration" },
    capturedAt, status: index === 0 ? "recognized" : "held", provenance: "synthetic",
    contributors: actors,
    evidence: [{ id: `benchmark-${index + 1}`, label: "Three independently attested workload pairs",
      summary: "Each synthetic pair compares 6,000 with 4,800 CPU seconds under the same toolchain and assurance.", url: null }],
    valuation: { amountMinor: value.amountMinor, band: value.band, policyRevision: value.policyRevision,
      policyDigest: value.policyDigest, evidenceDigest: value.evidenceDigest, ruleId: value.ruleId,
      resultDigest: decision.resultDigest,
      allocations: value.allocations.map(item => ({ contributorId: item.beneficiaryId, amountMinor: item.minor })),
      explanation: [
        { label: "Matched workload", detail: `The smallest observed saving is ${seconds.toLocaleString("en-US")} CPU seconds (${percent}%) with equivalent assurance.` },
        { label: `${value.band} threshold`, detail: `Every pair meets the required savings of ${threshold.cpuSecondsSaved.toLocaleString("en-US")} seconds and ${threshold.percentSaved}% for this band.` },
        { label: "Conserved allocation", detail: `One pool of ${(value.amountMinor / policy.scale).toFixed(2)} hypothetical points, split as ${shares}.` },
      ] },
    accounting: index === 0 ? "disabled" : "held", earned: false,
  };
});
console.log(JSON.stringify({
  records, actorIds: actors.map(actor => actor.id),
  writes: decisions.flatMap(({ valuation, resultDigest }, index) => valuation ? [{
    payload: JSON.stringify(valuation), digest: resultDigest,
    accountingEvidence: index === 0 ? factDigest(events[index].evidence.accounting) : null,
  }] : []),
}));

processor.close();
