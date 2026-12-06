// Local throughput and revocation diagnostic for the actual processor.
// The acceptance benchmark separately requires matched foreground workload pairs.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { generateKeyPairSync } from "node:crypto";
import { mkdtempSync, readFileSync, rmSync, statSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { pathToFileURL } from "node:url";
import { sha256 } from "../../lib/recognition/automated/evaluate.mjs";
import { canonicalE02WorkId } from "../../lib/recognition/processing/semantic-effects.mjs";
import { attestAccounting, benchmark, benchmarkPacket, trust } from "../recognition-automated/synthetic.mjs";

const reference = process.env.LTS_PIPELINE_BASELINE_ROOT;
const modulePath = reference ? pathToFileURL(join(reference, "lib/recognition/processing/processor.mjs"))
  : new URL("../../lib/recognition/processing/processor.mjs", import.meta.url);
const boot = performance.now();
const { RecognitionProcessor, prepareProcessingPage, processingPageDigest, signProcessingPermit,
  signE02ReleaseFrontier, signReviewPermit } = await import(modulePath);
const moduleMs = performance.now() - boot;
const reuse = process.argv.includes("--reuse");
const single = process.argv.includes("--single");
const strict = process.argv.includes("--strict-review");
const retained = process.argv.includes("--retained");
if (retained && (!strict || single || !process.env.LTS_RETAINED_GIT || !process.env.LTS_RETAINED_REPOSITORY_EVIDENCE)) {
  throw new Error("--retained requires --strict-review and both LTS_RETAINED_GIT and LTS_RETAINED_REPOSITORY_EVIDENCE");
}
if (strict && reference) throw new Error("The frozen baseline has no strict cut review");
const volume = single ? 1 : 1250;
const pageSize = single ? 1 : 16;
const prepared = prepareProcessingPage && !process.argv.includes("--raw");
const fixtureStart = performance.now();
function fixtureBenchmark(details, alias = null) {
  const body = { ...benchmark(6000, 4800, ["github:1000"]), ...details };
  if (!strict) return benchmarkPacket(body);
  const { baselineArtifactSha256, candidateArtifactSha256, workloadSha256, toolchainSha256, protocolSha256 } = body;
  body.workId = alias ?? canonicalE02WorkId({ baselineArtifactSha256, candidateArtifactSha256, workloadSha256,
    toolchainSha256, protocolSha256 });
  return attestAccounting(benchmarkPacket(body));
}
const shared = fixtureBenchmark({});
const rows = Array.from({ length: volume }, (_, index) => {
  const locator = "fixture:deferred-" + index;
  const artifact = sha256(locator + ":candidate");
  return index % 8 === 0
    ? { locator, revision: "v1", kind: "automated", evidence: reuse ? shared : fixtureBenchmark({
      workId: locator, targetId: locator, candidateArtifactSha256: artifact, baselineArtifactSha256: sha256(locator + ":baseline") }) }
    : { locator, revision: "v1", kind: "unsupported", evidence: { category: "F02", artifactSha256: artifact, targetId: locator } };
});
const examples = [], overlap = new Map();
if (retained) {
  function addOverlap(name, disputed) {
    const targetId = `fixture:overlap-${name}`;
    const details = { targetId, baselineArtifactSha256: sha256(`${name}:before`), candidateArtifactSha256: sha256(`${name}:after`) };
    const original = fixtureBenchmark(details);
    const changed = { ...original.source.body, ...details };
    if (disputed) {
      changed.workloadSha256 = sha256(`${name}:other-workload`);
      changed.measurements = changed.measurements.map(row => ({ ...row,
        baselineWorkloadSha256: changed.workloadSha256, candidateWorkloadSha256: changed.workloadSha256 }));
    }
    const second = fixtureBenchmark(changed, disputed ? null : `${targetId}-alias`);
    overlap.set(targetId, disputed ? ["held", "held"] : ["duplicate", "hypothetical"]);
    examples.push({ kind: "automated", evidence: original }, { kind: "automated", evidence: second });
  }
  addOverlap("alias", false);
  addOverlap("disputed", true);
}
const fixtureMs = performance.now() - fixtureStart;

async function acquireRetained() {
  const repository = process.env.LTS_RETAINED_GIT;
  const projections = process.env.LTS_RETAINED_REPOSITORY_EVIDENCE;
  const { readLocalGitEvidenceBatch, verifyRetainedProjection } = await import("../../lib/recognition/implementation/repository-evidence.mjs");
  const { prepareMathematicalTransfer, prepareProofReplacement } = await import("../../lib/recognition/processing/source-preparation.mjs");
  let projectionBytes = 0;
  const start = performance.now();
  const cpu = process.cpuUsage();
  const pinned = (name, digest) => {
    const bytes = readFileSync(join(projections, name));
    projectionBytes += bytes.length;
    return verifyRetainedProjection(bytes, digest);
  };
  const metadata = pinned("github-metadata.json", "a1aec7a3d4f5461521215f897edf211d929714f5a4089b06345f52efac7cc5bd").results;
  const exact = pinned("case-verdicts.json", "66a760cecf91b9908783d26df53a908f92820dadf35003d47789e97c6a8c71f4");
  const packets = [
    [19919, "statements/oeis-a282504.lean", null, metadata.commit_2978237d],
    [25875, "proofs/oeis-a282504.lean", exact.A282504_25875],
    [34263, "proofs/oeis-a288020.lean", exact.E01_34263, metadata.commit_2aab44b3],
  ].map(([pr, path, verification, headCommit]) => ({ path, headCommit,
    pullRequest: metadata["pr_" + pr], ordinary: verification ? [verification] : [] }));
  const witnesses = readLocalGitEvidenceBatch(repository, packets.map(({ path, pullRequest }) => ({
    head: pullRequest.data.head_sha, path, landing: pullRequest.data.merge_commit_sha,
    mainAnchor: "9fd99719b2f7a8dfaca252a1d55c8d2db9e956bd",
  })));
  const [origin, proof, replacement] = packets.map(({ pullRequest, ordinary, headCommit }, index) => ({
    repository: metadata.upstream, pullRequest, ordinary, headCommit, git: witnesses[index],
  }));
  const source = [
    { kind: "repository", evidence: origin },
    { kind: "transfer", evidence: prepareMathematicalTransfer(repository, origin, proof) },
    { kind: "proof-replacement", evidence: prepareProofReplacement(repository, replacement) },
  ];
  const used = process.cpuUsage(cpu);
  return { source, metrics: { wallMs: performance.now() - start, parentCpuMs: (used.user + used.system) / 1000, projectionBytes } };
}

let retainedAcquisition = null;
const retainedPositions = [1, 2, 3];
if (retained) {
  const acquired = await acquireRetained();
  retainedAcquisition = acquired.metrics;
  for (const [index, observation] of acquired.source.entries()) {
    const position = retainedPositions[index];
    rows[position] = { ...rows[position], ...observation };
  }
  for (const [index, observation] of examples.entries()) rows[9 + index] = { ...rows[9 + index], ...observation };
}
const custodyStart = performance.now();
const custodyCpu = process.cpuUsage();
const pages = [];
const handles = new Map();
for (let offset = 0; offset < volume; offset += pageSize) {
  const members = rows.slice(offset, offset + pageSize);
  const handle = prepared ? prepareProcessingPage(members) : null;
  if (handle) handles.set(offset + 1, handle);
  pages.push([offset + 1, members.length, handle?.digest ?? processingPageDigest(members)]);
}
const custodyMs = performance.now() - custodyStart;
const custodyUsed = process.cpuUsage(custodyCpu);
const manifest = { stream: "fixture:deferred", generation: "fixture:local", lane: "prospective", first: 1, last: volume, pages };
const { privateKey, publicKey } = generateKeyPairSync("ed25519");
const effectKeys = strict ? generateKeyPairSync("ed25519") : null;
const issuer = "fixture:capacity";
const effectIssuer = "fixture:effect-authority";
let capacity = true;
let reads = 0;
const open = () => new RecognitionProcessor(database, { manifests: [manifest], evaluationTrust: trust,
  ...(effectKeys ? { effectAuthority: { issuer: effectIssuer, publicKey: effectKeys.publicKey } } : {}),
  capacity: { issuer, publicKey, observe: () => capacity } });
const directory = mkdtempSync(join(tmpdir(), "lts-deferred-"));
const database = join(directory, "checkpoints.sqlite");
let processor = open();

function run(first, load) {
  const address = { stream: manifest.stream, generation: manifest.generation, first };
  const body = processor.permitBinding(address, { expiresAtMs: Date.now() + 10_000, reservation: "fixture:isolated" });
  return processor.processDeferredPage({ ...address, permit: signProcessingPermit(issuer, body, privateKey) }, load);
}
const read = async ({ first, count }) => {
  reads++;
  return handles.get(first) ?? rows.slice(first - 1, first + count - 1);
};
function crashCapture(position, crashAfterCommit) {
  // A separate fresh Node process exits without closing SQLite or acknowledging the page.
  const child = `
    import { createPublicKey, generateKeyPairSync } from "node:crypto";
    import { readFileSync } from "node:fs";
    import { RecognitionProcessor, signProcessingPermit } from "${modulePath}";
    const wire = JSON.parse(readFileSync(0, "utf8"));
    const { privateKey, publicKey } = generateKeyPairSync("ed25519");
    const evaluationTrust = new Map(wire.trust.map(([id, kind, key]) => [id, { kind, publicKey: createPublicKey(key) }]));
    const database = new RecognitionProcessor(wire.database, { manifests: [wire.manifest], evaluationTrust,
      capacity: { issuer: wire.issuer, publicKey, observe: ({ phase }) => {
        if (!wire.crashAfterCommit && phase === "before-commit") process.exit(79);
        return true;
      } },
    });
    const body = database.permitBinding(wire.address, { expiresAtMs: Date.now() + 10_000, reservation: "fixture:recovery" });
    const outcome = database.processBatch({ ...wire.address, permit: signProcessingPermit(wire.issuer, body, privateKey),
      records: wire.rows });
    process.exit(outcome.state === "captured" ? 80 : 1);
  `;
  const wireTrust = [...trust].map(([id, entry]) => [id, entry.kind, entry.publicKey.export({ type: "spki", format: "pem" })]);
  const address = { stream: manifest.stream, generation: manifest.generation, first: position };
  const start = performance.now();
  const result = spawnSync(process.execPath, ["--input-type=module", "-e", child], { encoding: "utf8", timeout: 5000,
    input: JSON.stringify({ database, manifest, issuer, address, trust: wireTrust,
      crashAfterCommit, rows: rows.slice(position - 1, position - 1 + pageSize) }) });
  assert.equal(result.status, crashAfterCommit ? 80 : 79, result.stderr || String(result.error ?? ""));
  const inspection = new DatabaseSync(database, { readOnly: true });
  try {
    assert.equal(inspection.prepare("SELECT next_position FROM processing_scope").get().next_position,
      position + (crashAfterCommit ? pageSize : 0));
  } finally {
    inspection.close();
  }
  return performance.now() - start;
}

try {
  const firstStart = performance.now();
  const first = await run(1, read);
  const firstPageMs = performance.now() - firstStart;
  assert.equal(first.captured, pageSize);
  if (retained) {
    const real = retainedPositions.map(index => first.decisions[index]);
    assert.ok(real.every(decision => decision.earned === false && decision.valuation === null));
    assert.deepEqual(real[1].categories, ["C02", "C07"]);
    assert.equal(real[1].observedEffect, "attributed_strategy_in_distinct_accepted_derivation");
    assert.equal(real[2].category, "E01");
    assert.equal(real[2].comparison.candidateChars, 578);
  }
  let withdrawalMs = null;
  if (!single) {
    let withdrawalAt;
    const overlap = await run(first.next, async address => {
      const records = await read(address);
      withdrawalAt = performance.now();
      capacity = false;
      return records;
    });
    withdrawalMs = performance.now() - withdrawalAt;
    assert.equal(overlap.state, "capacity-held");
    assert.equal(overlap.captured, 0);
    assert.equal((await run(first.next, read)).state, "capacity-held");
    assert.equal(reads, 2);
  }

  capacity = true;
  let recovery = null;
  if (retained) {
    const lock = new DatabaseSync(database);
    lock.exec("BEGIN IMMEDIATE");
    const lockedAt = performance.now();
    try {
      const withheld = await run(first.next, read);
      assert.equal(withheld.state, "sink-busy");
      assert.equal(withheld.captured, 0);
    } finally {
      lock.close();
    }
    const lockedSinkHoldMs = performance.now() - lockedAt;
    processor.close();
    const beforeCommitMs = crashCapture(first.next, false);
    const afterCommitMs = crashCapture(first.next, true);
    processor = open();
    recovery = { lockedSinkHoldMs, beforeCommitMs, afterCommitMs };
  }
  const start = performance.now();
  const cpu = process.cpuUsage();
  let captured = first.captured;
  let next = first.next;
  const awaitingReview = decision => decision.reasons.includes("complete_effect_review_required")
    || (decision.status === "held" && decision.valuation);
  let valuedHeld = first.decisions.filter(awaitingReview).length;
  if (recovery) {
    const committed = await run(first.next, read);
    assert.equal(committed.state, "replay");
    assert.equal(committed.captured, 0);
    assert.equal(committed.next, first.next + pageSize);
    assert.equal(committed.decisions.length, pageSize);
    valuedHeld += committed.decisions.filter(awaitingReview).length;
    recovery.reopenAndExactReplayMs = performance.now() - start;
    captured += pageSize;
  }
  for (const [position] of pages.slice(recovery ? 2 : 1)) {
    const result = await run(position, read);
    assert.ok(["captured", "complete"].includes(result.state));
    captured += result.captured;
    next = result.next;
    assert.ok(result.decisions.every(row => row.earned === false));
    valuedHeld += result.decisions.filter(awaitingReview).length;
  }
  const elapsedMs = performance.now() - start;
  const used = process.cpuUsage(cpu);
  assert.equal(captured, volume);
  if (!reference || !reuse) assert.equal(valuedHeld, Math.ceil(volume / 8) + examples.length);
  assert.equal(next, volume + 1);
  const replayStart = performance.now();
  assert.deepEqual((await run(1, read)).decisions, first.decisions);
  const replayMs = performance.now() - replayStart;
  const review = [], overlapReview = [];
  if (strict) {
    const declared = new Map();
    for (const row of rows.filter(row => row.kind === "automated")) {
      const { targetId } = row.evidence.source.body;
      if (!declared.has(targetId)) declared.set(targetId, row.evidence);
    }
    for (const evidence of declared.values()) {
      const start = performance.now();
      const { targetId, purposeId, workloadSha256, toolchainSha256, protocolSha256,
        baselineArtifactSha256, candidateArtifactSha256 } = evidence.source.body;
      const address = { targetId, purposeId };
      const binding = processor.reviewBinding(address, { expiresAtMs: Date.now() + 10_000, reservation: "fixture:isolated" });
      const permit = signReviewPermit(issuer, binding, privateKey);
      const frontier = signE02ReleaseFrontier(effectIssuer, { ...address, cutDigest: binding.cutDigest,
        workloadSha256, toolchainSha256, protocolSha256, releases: [baselineArtifactSha256, candidateArtifactSha256],
        accountingScopes: [evidence.accounting.body.scopeDigest] }, effectKeys.privateKey);
      const outcome = processor.reviewTarget({ ...address, permit, frontier });
      assert.equal(outcome.state, "complete");
      assert.ok(outcome.decisions.every(decision => decision.earned === false));
      assert.deepEqual(outcome.decisions.map(decision => decision.status).sort(), overlap.get(targetId) ?? ["hypothetical"]);
      const elapsed = performance.now() - start;
      if (overlap.has(targetId)) overlapReview.push(elapsed);
      review.push(elapsed);
    }
  }
  const walBytes = statSync(database + "-wal").size;
  if (retained) {
    const audit = new DatabaseSync(database, { readOnly: true });
    try {
      const facts = audit.prepare("SELECT count(*) AS total FROM processing_fact").get().total;
      const observations = audit.prepare("SELECT count(*) AS total FROM processing_observation").get().total;
      assert.equal(facts, reuse ? volume - Math.ceil(volume / 8) + 1 : volume);
      assert.equal(observations, volume);
    } finally {
      audit.close();
    }
  }
  processor.close();
  console.log(JSON.stringify({ mode: reference ? "pinned-original" : prepared ? "prepared" : "raw", reuse,
    captured, distinctFacts: reuse ? volume - Math.ceil(volume / 8) + 1 : volume, valuedHeld, pageSize,
    moduleMs, fixtureMs, custodyMs, custodyCpuMs: (custodyUsed.user + custodyUsed.system) / 1000,
    firstPageMs, elapsedMs, replayMs, withdrawalMs, commits: pages.length,
    strictReviews: review.length, strictReviewWallMs: review.reduce((sum, value) => sum + value, 0),
    strictReviewP95Ms: review.sort((a, b) => a - b)[Math.ceil(review.length * .95) - 1] ?? null,
    drainedPerSecond: single ? null : (captured - first.captured - (recovery ? pageSize : 0)) / (elapsedMs / 1000), cpuMs: (used.user + used.system) / 1000,
    peakRssKiB: process.resourceUsage().maxRSS, walBytes, finalDatabaseBytes: statSync(database).size,
    ...(retained ? { retainedAcquisition, retainedObservations: retainedPositions.length, overlapReviewMs: overlapReview,
      recovery, measuredStagesMs: retainedAcquisition.wallMs + custodyMs + firstPageMs + withdrawalMs
        + recovery.lockedSinkHoldMs + recovery.beforeCommitMs + recovery.afterCommitMs + elapsedMs + replayMs
        + review.reduce((sum, value) => sum + value, 0) } : {}) }));
} finally {
  processor.close();
  rmSync(directory, { force: true, recursive: true });
}
