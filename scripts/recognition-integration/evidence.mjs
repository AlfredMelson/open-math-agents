import { generateKeyPairSync } from "node:crypto";
import { benchmark, benchmarkPacket, attestAccounting, trust } from "../recognition-automated/synthetic.mjs";
import { RecognitionProcessor, prepareProcessingPage, signE02ReleaseFrontier, signProcessingPermit,
  signReviewPermit } from "../../lib/recognition/processing/processor.mjs";
import { canonicalE02WorkId } from "../../lib/recognition/processing/semantic-effects.mjs";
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
const comparisonOf = ({ baselineArtifactSha256, candidateArtifactSha256, workloadSha256, toolchainSha256, protocolSha256 }) =>
  ({ baselineArtifactSha256, candidateArtifactSha256, workloadSha256, toolchainSha256, protocolSha256 });
const events = cases.map((item, index) => {
  if (index === 2) {
    return { locator: item.id, revision: "v1", kind: "unsupported",
      evidence: { category: "E01", artifactSha256: sha256("shorter fixture proof"), targetId: item.target } };
  }
  const fact = { ...benchmark(6000, 4800, actors.map(actor => actor.id)),
    targetId: item.target.toLowerCase(),
    baselineArtifactSha256: sha256(`fixture baseline ${index}`),
    candidateArtifactSha256: sha256(`fixture candidate ${index}`) };
  fact.workId = canonicalE02WorkId(comparisonOf(fact));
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
function reviewBenchmark(packet, scopeDigest) {
  const { targetId, purposeId, workloadSha256, toolchainSha256, protocolSha256,
    baselineArtifactSha256, candidateArtifactSha256 } = packet.source.body;
  const address = { targetId, purposeId };
  const binding = processor.reviewBinding(address, expiry());
  const frontier = signE02ReleaseFrontier(effectIssuer, {
    cutDigest: binding.cutDigest, ...address, workloadSha256, toolchainSha256, protocolSha256,
    releases: [baselineArtifactSha256, candidateArtifactSha256], accountingScopes: [scopeDigest],
  }, effects.privateKey);
  return processor.reviewTarget({ ...address, frontier, permit: signReviewPermit("fixture:capacity", binding, privateKey) });
}
const ready = events[0].evidence;
const scopeDigest = ready.accounting.body.scopeDigest;
const recognized = reviewBenchmark(ready, scopeDigest);
const pendingAccounting = reviewBenchmark(events[1].evidence, sha256("fixture coverage still unresolved"));
processor.close();
// The held record displays evaluator arithmetic only. Its complete-cut review supplies no writer binding.
const decisions = [recognized.decisions[0], evaluateAutomated(events[1].evidence, trust), result.decisions[2]];
const semanticBinding = decisions[0]?.semanticBinding;
if (result.state !== "complete" || recognized.state !== "complete" || pendingAccounting.state !== "complete" ||
    result.decisions.length !== events.length || result.decisions.some(row => row.valuation) ||
    recognized.decisions.length !== 1 || pendingAccounting.decisions.length !== 1 ||
    pendingAccounting.decisions[0].status !== "held" || pendingAccounting.decisions[0].semanticBinding) {
  throw new Error("The processor did not capture and review the exact synthetic cohort");
}
if (decisions.some(row => !row || row.earned !== false || row.issuanceEnabled !== false) ||
    decisions[0].status !== "hypothetical" || decisions[1].status !== "held" || decisions[2].status !== "pending" ||
    decisions[2].valuation !== null) {
  throw new Error("The fixture did not produce the expected shadow recognition states");
}
if (semanticBinding?.canonicalWorkId !== ready.source.body.workId ||
    semanticBinding.scopeDigest !== scopeDigest ||
    Object.entries(comparisonOf(ready.source.body)).some(([key, value]) => semanticBinding.comparisonSource?.[key] !== value)) {
  throw new Error("The strict shadow binding did not match the verified comparison and accounting scope");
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
const { workloadSha256, toolchainSha256, protocolSha256 } = semanticBinding.comparisonSource;
console.log(JSON.stringify({
  records, actorIds: actors.map(actor => actor.id),
  frontierDigest: semanticBinding.frontierDigest,
  frontierContext: { workloadSha256, toolchainSha256, protocolSha256 },
  writes: decisions.flatMap(({ valuation, resultDigest }, index) => valuation ? [{
    payload: JSON.stringify(valuation), digest: resultDigest,
    semanticBinding: index === 0 ? {
      sourceBody: ready.source.body, sourceDigest: factDigest(ready.source), identityDigest: factDigest(ready.identity),
      accountingIssuer: ready.accounting.issuer, accountingDigest: factDigest(ready.accounting),
      scopeDigest: semanticBinding.scopeDigest, frontierDigest: semanticBinding.frontierDigest,
    } : null,
  }] : []),
}));
