// Standalone qualification probe. A nonzero exit reports an open gate failure.
import assert from "node:assert/strict";
import { generateKeyPairSync } from "node:crypto";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { evaluateAutomated, sha256 } from "../../lib/recognition/automated/evaluate.mjs";
import { RecognitionProcessor, processingPageDigest, signProcessingPermit } from "../../lib/recognition/processing/processor.mjs";
import { attestAccounting, benchmark, benchmarkPacket, trust } from "../recognition-automated/synthetic.mjs";

const issuer = "fixture:independent-permutation";
const { publicKey, privateKey } = generateKeyPairSync("ed25519");
const entries = ["a", "b"].map(suffix => {
  const id = `fixture:${suffix}`;
  const evidence = attestAccounting(benchmarkPacket({ ...benchmark(6000, 4800), workId: id,
    candidateArtifactSha256: sha256(`candidate-${suffix}`) }));
  // Control the arithmetic so blocked source admission cannot look like symmetry.
  const isolated = evaluateAutomated(evidence, trust);
  assert.equal(isolated.status, "hypothetical");
  assert.equal(isolated.valuation?.amountMinor, 300);
  const records = [{ locator: id, revision: "v1", kind: "automated", evidence }];
  const manifest = { stream: id, generation: "fixture:cohort", lane: "prospective", first: 1, last: 1,
    pages: [[1, 1, processingPageDigest(records)]] };
  return { manifest, request: { stream: id, generation: manifest.generation, first: 1, records } };
});
const options = { manifests: entries.map(entry => entry.manifest), evaluationTrust: trust,
  capacity: { issuer, publicKey, observe: () => true } };

function run(file, order) {
  const outcomes = order.map(({ request }) => {
    const processor = new RecognitionProcessor(file, options);
    try {
      const body = processor.permitBinding(request, { reservation: "fixture:slot", expiresAtMs: Date.now() + 10_000 });
      const outcome = processor.processBatch({ ...request, permit: signProcessingPermit(issuer, body, privateKey) });
      assert.equal(outcome.state, "complete");
      assert.equal(outcome.captured, 1);
      assert.equal(outcome.decisions.length, 1);
      const result = outcome.decisions[0];
      assert.equal(result.workId, request.stream);
      assert.equal(result.earned, false);
      assert.equal(result.issuanceEnabled, false);
      return { workId: result.workId, status: result.status, amountMinor: result.valuation?.amountMinor ?? null,
        reasons: result.reasons };
    } finally {
      processor.close();
    }
  });
  console.log(JSON.stringify({ arrivalOrder: order.map(entry => entry.manifest.stream), outcomes }));
  return outcomes.sort((a, b) => a.workId.localeCompare(b.workId));
}

const directory = mkdtempSync(join(tmpdir(), "lts-processor-order-"));
try {
  const forward = run(join(directory, "forward.db"), entries);
  const reverse = run(join(directory, "reverse.db"), [...entries].reverse());
  const permutationInvariant = JSON.stringify(forward) === JSON.stringify(reverse);
  const unresolvedStaysOnHold = [...forward, ...reverse].every(result => ["held", "pending"].includes(result.status)
    && !result.reasons.includes("ready_for_authorized_local_shadow_writer"));
  if (!permutationInvariant || !unresolvedStaysOnHold) {
    console.error("GATE FAILURE: The same evidence cut must preserve both unresolved candidates without granting precedence or writer eligibility by arrival order.");
    process.exitCode = 1;
  } else {
    console.log("PASS: Both arrival orders preserve the same unresolved candidate dispositions.");
  }
} finally {
  rmSync(directory, { recursive: true, force: true });
}
