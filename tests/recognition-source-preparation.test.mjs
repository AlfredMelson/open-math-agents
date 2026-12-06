import assert from "node:assert/strict";
import { generateKeyPairSync } from "node:crypto";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { readLocalGitEvidence, verifyRetainedProjection } from "../lib/recognition/implementation/repository-evidence.mjs";
import { capturedRecord } from "../lib/recognition/processing/evidence.mjs";
import {
  RecognitionProcessor, processingPageDigest, signProcessingPermit,
} from "../lib/recognition/processing/processor.mjs";
import {
  prepareCompleteProof, prepareMathematicalTransfer, prepareProofReplacement,
} from "../lib/recognition/processing/source-preparation.mjs";

test("contributors cannot supply transfer, proof-length, amount, or priority assessments as source evidence", () => {
  for (const [kind, evidence] of [
    ["transfer", { origin: {}, use: {}, link: {}, review: { originPriority: "no_conflict_observed" } }],
    ["proof-replacement", { release: {}, comparison: { passesLegacyGate: true }, amountMinor: 2000 }],
    ["complete-proof", { release: {}, scope: {}, amountMinor: 2000 }],
  ]) {
    assert.throws(() => capturedRecord({ locator: "fixture:untrusted", revision: "v1", kind, evidence }),
      /expected locally prepared repository evidence/);
  }
});

const repo = process.env.LTS_RETAINED_GIT;
const retained = process.env.LTS_RETAINED_REPOSITORY_EVIDENCE;
const initialAnchor = "9fd99719b2f7a8dfaca252a1d55c8d2db9e956bd";

test("retained public transfer, proof replacement and complete-proof evidence runs through the deferred processor",
  { skip: !repo || !retained ? "Requires the retained Git checkout and pinned repository-first projections" : false },
  async t => {
    const pinned = (name, digest) => verifyRetainedProjection(readFileSync(join(retained, name)), digest);
    const metadata = pinned("github-metadata.json", "a1aec7a3d4f5461521215f897edf211d929714f5a4089b06345f52efac7cc5bd").results;
    const exact = pinned("case-verdicts.json", "66a760cecf91b9908783d26df53a908f92820dadf35003d47789e97c6a8c71f4");
    const packet = (pr, path, verification, headCommit) => {
      const pullRequest = metadata["pr_" + pr];
      return { repository: metadata.upstream, pullRequest, ordinary: verification ? [verification] : [], headCommit,
        git: readLocalGitEvidence(repo, { head: pullRequest.data.head_sha, path,
          landing: pullRequest.data.merge_commit_sha, mainAnchor: initialAnchor }) };
    };
    const origin = packet(19919, "statements/oeis-a282504.lean", null, metadata.commit_2978237d);
    const use = packet(25875, "proofs/oeis-a282504.lean", exact.A282504_25875);
    const replacement = packet(34263, "proofs/oeis-a288020.lean", exact.E01_34263, metadata.commit_2aab44b3);
    const wrap = (id, kind, evidence) => ({ locator: "public:pr-" + id, revision: "retained", kind, evidence });
    const transfer = prepareMathematicalTransfer(repo, origin, use);
    const proof = prepareProofReplacement(repo, replacement);
    const completeProof = prepareCompleteProof(repo, use);
    const records = [
      wrap(25875, "transfer", transfer),
      wrap(34263, "proof-replacement", proof),
      wrap("34263-without-verdict", "proof-replacement", prepareProofReplacement(repo, { ...replacement, ordinary: [] })),
      wrap("25875-wrong-origin", "transfer", prepareMathematicalTransfer(repo, replacement, use)),
      wrap("34263-release-only", "repository", replacement),
      wrap("25875-second-route", "transfer", transfer),
      wrap("25875-complete-proof", "complete-proof", completeProof),
      wrap("25875-complete-proof-other-route", "complete-proof", completeProof),
      wrap("34263-complete-proof", "complete-proof", prepareCompleteProof(repo, replacement)),
      wrap("25875-unverified-proof", "complete-proof", prepareCompleteProof(repo, { ...use, ordinary: [] })),
    ];
    const manifest = { stream: "public:retained", generation: "test-run", lane: "prospective",
      first: 1, last: records.length, pages: [[1, records.length, processingPageDigest(records)]] };
    const issuer = "test:isolated-capacity";
    const keys = generateKeyPairSync("ed25519");
    const directory = mkdtempSync(join(tmpdir(), "lts-retained-replay-"));
    const processor = new RecognitionProcessor(join(directory, "test.sqlite"), {
      manifests: [manifest], capacity: { issuer, publicKey: keys.publicKey, observe: () => true },
    });
    t.after(() => {
      processor.close();
      rmSync(directory, { recursive: true, force: true });
    });
    const address = { stream: manifest.stream, generation: manifest.generation, first: 1 };
    const run = () => {
      const body = processor.permitBinding(address, { reservation: "test:isolated", expiresAtMs: Date.now() + 10_000 });
      return processor.processDeferredPage({ ...address, permit: signProcessingPermit(issuer, body, keys.privateKey) },
        async () => records);
    };
    const { state, decisions } = await run();
    assert.equal(state, "complete");
    assert.ok(decisions.every(row => row.valuation === null && row.earned === false));
    assert.equal(decisions[0].observedEffect, "attributed_strategy_in_distinct_accepted_derivation");
    assert.equal(decisions[0].observedEffectId, decisions[0].workId);
    assert.equal(decisions[0].sourceActor, "github:37386791");
    assert.equal(decisions[0].downstreamActor, "github:54026576");
    assert.deepEqual(decisions[0].categories, ["C02", "C07"]);
    assert.deepEqual(decisions[0].reasons, ["origin_priority_or_independence_unresolved"]);
    assert.equal(decisions[1].category, "E01");
    assert.match(decisions[1].observedEffectId, /^proof-replacement:[a-f0-9]{64}$/u);
    assert.equal(decisions[1].comparison.incumbentChars, 2690);
    assert.equal(decisions[1].comparison.candidateChars, 578);
    assert.deepEqual(decisions[1].reasons, ["legacy_lexical_gate_met_supplemental_value_unresolved"]);
    assert.equal(decisions[2].category, null);
    assert.equal(decisions[2].observedEffectId, undefined);
    assert.equal(decisions[3].observedEffect, undefined);
    assert.equal(decisions[4].category, null);
    assert.equal(decisions[5].workId, decisions[0].workId);
    assert.deepEqual(decisions[5], decisions[0]);
    const complete = decisions[6];
    assert.equal(complete.proofScope.publicationKind, "added_proof_file");
    assert.equal(complete.proofScope.polarity, "proof");
    assert.equal(complete.sourceActor, "github:54026576");
    assert.equal(complete.proofScope.claimScopeId, complete.workId);
    assert.deepEqual(complete.candidateCategories, ["A01", "A02"]);
    assert.equal(complete.verificationEvidence[0].runId, 46134315753);
    assert.ok(complete.gaps.includes("beneficiary_entitlement_unresolved"));
    assert.ok(complete.gaps.includes("ordinary_checked_statement_tree_not_retained"));
    assert.deepEqual(complete.reasons, ["no_calibrated_complete_proof_valuation_rule"]);
    assert.deepEqual(complete, decisions[7]);
    assert.equal(decisions[8].proofScope.publicationKind, "replacement");
    assert.equal(decisions[8].proofScope.polarity, "disproof");
    assert.deepEqual(decisions[8].reasons, ["existing_published_proof_method_value_unresolved"]);
    assert.equal(decisions[9].proofScope, undefined);
    const replay = await run();
    assert.equal(replay.state, "replay");
    assert.deepEqual(replay.decisions, decisions);
  });
