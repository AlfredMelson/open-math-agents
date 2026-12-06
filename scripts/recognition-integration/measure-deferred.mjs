// Local throughput and revocation diagnostic for the actual processor.
// The acceptance benchmark separately requires matched foreground workload pairs.
import assert from "node:assert/strict";
import { generateKeyPairSync } from "node:crypto";
import { mkdtempSync, rmSync, statSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { sha256 } from "../../lib/recognition/automated/evaluate.mjs";
import { RecognitionProcessor, processingPageDigest, signProcessingPermit } from "../../lib/recognition/processing/processor.mjs";
import { benchmark, benchmarkPacket, trust } from "../recognition-automated/synthetic.mjs";

const volume = 1250;
const pageSize = 16;
const directory = mkdtempSync(join(tmpdir(), "lts-deferred-"));
const database = join(directory, "checkpoints.sqlite");
const rows = Array.from({ length: volume }, (_, index) => {
  const locator = "fixture:deferred-" + index;
  const artifact = sha256(locator + ":candidate");
  return index % 8 === 0
    ? { locator, revision: "v1", kind: "automated", evidence: benchmarkPacket({ ...benchmark(6000, 4800, ["github:1000"]),
      workId: locator, targetId: locator, candidateArtifactSha256: artifact, baselineArtifactSha256: sha256(locator + ":baseline") }) }
    : { locator, revision: "v1", kind: "unsupported", evidence: { category: "F02", artifactSha256: artifact, targetId: locator } };
});
const pages = [];
for (let offset = 0; offset < volume; offset += pageSize) {
  const members = rows.slice(offset, offset + pageSize);
  pages.push([offset + 1, members.length, processingPageDigest(members)]);
}
const manifest = { stream: "fixture:deferred", generation: "fixture:local", lane: "prospective", first: 1, last: volume, pages };
const { privateKey, publicKey } = generateKeyPairSync("ed25519");
const issuer = "fixture:capacity";
let capacity = true;
let reads = 0;
const processor = new RecognitionProcessor(database, { manifests: [manifest], evaluationTrust: trust,
  capacity: { issuer, publicKey, observe: () => capacity } });

function run(first, load) {
  const address = { stream: manifest.stream, generation: manifest.generation, first };
  const body = processor.permitBinding(address, { expiresAtMs: Date.now() + 10_000, reservation: "fixture:isolated" });
  return processor.processDeferredPage({ ...address, permit: signProcessingPermit(issuer, body, privateKey) }, load);
}
const read = async ({ first, count }) => {
  reads++;
  return rows.slice(first - 1, first + count - 1);
};
try {
  const first = await run(1, read);
  assert.equal(first.captured, pageSize);
  let withdrawalAt;
  const overlap = await run(first.next, async address => {
    const records = await read(address);
    withdrawalAt = performance.now();
    capacity = false;
    return records;
  });
  const withdrawalMs = performance.now() - withdrawalAt;
  assert.equal(overlap.state, "capacity-held");
  assert.equal(overlap.captured, 0);
  assert.equal((await run(first.next, read)).state, "capacity-held");
  assert.equal(reads, 2);

  capacity = true;
  const start = performance.now();
  const cpu = process.cpuUsage();
  let captured = first.captured;
  let next = first.next;
  let valuedHeld = first.decisions.filter(decision => decision.status === "held" && decision.valuation).length;
  for (const [position] of pages.slice(1)) {
    const result = await run(position, read);
    assert.ok(["captured", "complete"].includes(result.state));
    captured += result.captured;
    next = result.next;
    valuedHeld += result.decisions.filter(decision => decision.status === "held" && decision.valuation).length;
  }
  const elapsedMs = performance.now() - start;
  const used = process.cpuUsage(cpu);
  assert.equal(captured, volume);
  assert.equal(valuedHeld, Math.ceil(volume / 8));
  assert.equal(next, volume + 1);
  assert.deepEqual((await run(1, read)).decisions, first.decisions);
  const walBytes = statSync(database + "-wal").size;
  processor.close();
  console.log(JSON.stringify({ captured, valuedHeld, pageSize, elapsedMs, withdrawalMs,
    drainedPerSecond: (captured - first.captured) / (elapsedMs / 1000), cpuMs: (used.user + used.system) / 1000,
    peakRssKiB: process.resourceUsage().maxRSS, walBytes, finalDatabaseBytes: statSync(database).size }));
} finally {
  processor.close();
  rmSync(directory, { force: true, recursive: true });
}
