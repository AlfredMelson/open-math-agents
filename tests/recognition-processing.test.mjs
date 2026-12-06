import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { generateKeyPairSync } from "node:crypto";
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import test from "node:test";
import { sha256 } from "../lib/recognition/automated/evaluate.mjs";
import { readLocalGitEvidence, verifyRetainedProjection } from "../lib/recognition/implementation/repository-evidence.mjs";
import {
  RecognitionProcessor, prepareProcessingPage, processingPageDigest, processDeferredBatches,
  signProcessingPermit, signReviewPermit,
} from "../lib/recognition/processing/processor.mjs";
import { attestAccounting, benchmark, benchmarkPacket, trust } from "../scripts/recognition-automated/synthetic.mjs";

const capacityKeys = generateKeyPairSync("ed25519");
const issuer = "fixture:capacity";
const automated = (evidence, revision = "v1", locator = "fixture:benchmark") =>
  ({ locator, revision, kind: "automated", evidence });
const unsupported = category => ({ locator: "fixture:unscored-" + category.toLowerCase(), revision: "v1", kind: "unsupported",
  evidence: { category, artifactSha256: sha256("synthetic research evidence"), targetId: "fixture:research" } });

function source(stream, lane, groups) {
  let first = 1;
  const pages = groups.map(records => {
    const position = first;
    first += records.length;
    return [position, records.length, processingPageDigest(records)];
  });
  return { stream, generation: "fixture:generation", lane, first: 1, last: first - 1, pages };
}

function processor(t, manifests, extra = {}) {
  const scratch = mkdtempSync(join(tmpdir(), "lts-processing-test-"));
  const file = join(scratch, "recognition.db");
  const stores = [];
  const open = (overrides = {}) => {
    const db = new RecognitionProcessor(file, { manifests, evaluationTrust: trust,
      capacity: { issuer, publicKey: capacityKeys.publicKey, observe: () => true }, ...extra, ...overrides });
    stores.push(db);
    return db;
  };
  t.after(() => {
    for (const store of stores) store.close();
    rmSync(scratch, { recursive: true, force: true });
  });
  return { db: open(), file, open };
}

const request = ({ stream, generation }, first, records) => ({ stream, generation, first, records });

function authorized(db, input, overrides = {}) {
  const body = db.permitBinding(input, { reservation: "fixture:isolated-local", expiresAtMs: Date.now() + 10_000 });
  const permit = signProcessingPermit(issuer, { ...body, ...overrides }, capacityKeys.privateKey);
  return { ...input, permit };
}

function review(db, targetId, purposeId) {
  const address = { targetId, purposeId };
  const binding = db.reviewBinding(address, { reservation: "fixture:review", expiresAtMs: Date.now() + 10_000 });
  return db.reviewTarget({ ...address, permit: signReviewPermit(issuer, binding, capacityKeys.privateKey) });
}

test("the held E02 receipt survives durable checkpoint and restart without re-evaluating the replay", t => {
  const evidence = attestAccounting(benchmarkPacket(benchmark(6000, 4800, ["github:10", "github:20"])));
  const event = automated(evidence);
  const frontier = source("fixture:prospective", "prospective", [[event]]);
  const { db, open } = processor(t, [frontier]);
  const input = request(frontier, 1, [event]);
  const oldPermit = authorized(db, input);
  const outcome = db.processBatch(oldPermit);
  assert.equal(outcome.state, "complete");
  assert.equal(outcome.next, 2);
  assert.equal(outcome.decisions[0].status, "held");
  assert.equal(outcome.decisions[0].earned, false);
  assert.equal(outcome.decisions[0].valuation, null);
  assert.equal(outcome.decisions[0].resultDigest, null);
  db.close();
  const restarted = open({ evaluationTrust: new Map() });
  assert.equal(restarted.processBatch(oldPermit).state, "capacity-held");
  const replay = restarted.processBatch(authorized(restarted, input));
  assert.equal(replay.state, "replay");
  assert.equal(replay.captured, 0);
  assert.deepEqual(replay.decisions, outcome.decisions);
});

test("pending identity and accounting facts persist without giving first arrivals precedence", t => {
  const signed = benchmarkPacket(benchmark(6000, 4800));
  const entries = [
    automated({ source: signed.source }, "v1"), automated(signed, "v2"),
    automated(attestAccounting(signed), "v3"), automated(attestAccounting(signed), "v4"),
    automated(benchmarkPacket({ ...benchmark(6000, 4800), workId: "fixture:artificial-split" }), "v5"),
    automated(benchmarkPacket({ ...benchmark(6000, 4800), workId: "fixture:alternate-artifact",
      candidateArtifactSha256: sha256("alternate formatting of the same target") }), "v6"), unsupported("F02"),
  ];
  const frontier = source("fixture:prospective", "prospective", entries.map(event => [event]));
  const { db } = processor(t, [frontier]);
  const results = entries.map((event, index) => db.processBatch(authorized(db, request(frontier, index + 1, [event]))).decisions[0]);
  assert.deepEqual(results.map(row => row.status), ["pending", "held", "held", "held", "held", "held", "pending"]);
  assert.deepEqual(results[2], results[3]);
  assert.ok(results.every(row => row.resultDigest == null));
  assert.deepEqual(results[6].reasons, ["no_automated_valuation_rule"]);
  assert.ok(results.every(row => row.valuation === null));
  const { targetId, purposeId } = signed.source.body;
  const cut = review(db, targetId, purposeId);
  assert.equal(cut.state, "complete");
  assert.equal(cut.decisions.length, 3);
  assert.ok(cut.decisions.every(row => row.status === "held" && row.valuation === null));
});

test("exact repository evidence follows the shared adapter and unsupported results remain rate-free", t => {
  const directory = mkdtempSync(join(tmpdir(), "lts-processing-git-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const environment = { PATH: process.env.PATH || "/usr/bin:/bin", GIT_CONFIG_GLOBAL: "/dev/null",
    GIT_CONFIG_NOSYSTEM: "1", GIT_ALLOW_PROTOCOL: "", GIT_AUTHOR_NAME: "Synthetic fixture",
    GIT_AUTHOR_EMAIL: "fixture@example.invalid", GIT_COMMITTER_NAME: "Synthetic fixture",
    GIT_COMMITTER_EMAIL: "fixture@example.invalid" };
  const git = (...args) => execFileSync("git", ["-C", directory, ...args], { env: environment, stdio: ["ignore", "pipe", "ignore"] })
    .toString("utf8").trim();
  git("init", "--object-format=sha1", "-b", "main");
  git("commit", "--allow-empty", "-m", "Earlier fixture");
  mkdirSync(join(directory, "statements"));
  writeFileSync(join(directory, "statements/fixture-target.lean"), "Synthetic retained statement bytes\n");
  git("add", "statements/fixture-target.lean");
  git("commit", "-m", "Statement fixture");
  const head = git("rev-parse", "HEAD");
  const pin = (request, data) => {
    const bytes = Buffer.from(JSON.stringify({ request, http: 200, data }));
    return verifyRetainedProjection(bytes, sha256(bytes));
  };
  const name = "lefttosolve2/open-math-agents";
  const event = { locator: "fixture:statement", revision: "v1", kind: "repository", evidence: {
    repository: pin("repos/" + name, { id: 1471973920, full_name: name, default_branch: "main" }),
    pullRequest: pin("repos/" + name + "/pulls/7", { number: 7, head_sha: head, merge_commit_sha: head,
      actor: { id: 115, login: "fixture-author", type: "User" }, merged: true, merged_at: "2026-12-01T10:00:00Z", state: "closed" }),
    git: readLocalGitEvidence(directory, { head, path: "statements/fixture-target.lean", landing: head, mainAnchor: head }),
  } };
  const frontier = source("fixture:prospective", "prospective", [[event]]);
  const { db } = processor(t, [frontier]);
  const result = db.processBatch(authorized(db, request(frontier, 1, [event]))).decisions[0];
  assert.equal(result.status, "pending");
  assert.equal(result.sourceActor, "github:115");
  assert.equal(result.targetId, "fixture-target");
  assert.equal(result.verification, "unresolved");
  assert.equal(result.valuation, null);
});

test("historical is independently paused and lower priority, with rate-free cross-lane duplicate capture", t => {
  const signed = attestAccounting(benchmarkPacket(benchmark(6000, 4800)));
  const event = automated(signed);
  const prospective = source("fixture:prospective", "prospective", [[event]]);
  const historic = source("fixture:historic", "historical", [[event]]);
  const distinct = automated(benchmarkPacket({ ...benchmark(4000, 3400), workId: "fixture:archive-work",
    candidateArtifactSha256: sha256("a separately held archive artifact") }), "v1", "fixture:archive");
  const otherHistory = source("fixture:other-archive", "historical", [[distinct]]);
  let isPaused = true;
  const { db, file } = processor(t, [prospective, historic, otherHistory], { historical: { enableFixtures: true, isPaused: () => isPaused } });
  const historyRequest = request(historic, 1, [event]);
  assert.equal(db.processBatch(authorized(db, historyRequest)).state, "historical-closed");
  assert.equal(existsSync(file), false);
  isPaused = false;
  assert.equal(db.processBatch(authorized(db, historyRequest)).state, "prospective-priority");
  assert.equal(db.processBatch(authorized(db, request(prospective, 1, [event]))).state, "complete");
  const repeated = db.processBatch(authorized(db, historyRequest)).decisions[0];
  assert.equal(repeated.status, "pending");
  assert.deepEqual(repeated.reasons, ["historical_rate_free"]);
  assert.equal(repeated.valuation, null);
  const archived = db.processBatch(authorized(db, request(otherHistory, 1, [distinct]))).decisions[0];
  assert.deepEqual(archived.reasons, ["historical_rate_free"]);
  assert.equal(archived.valuation, null);
});

test("the completed cut is the same when a retained fixture was captured before prospective intake", t => {
  const signed = attestAccounting(benchmarkPacket(benchmark(6000, 4800)));
  const event = automated(signed);
  const historical = source("fixture:historic-first", "historical", [[event]]);
  const prospective = source("fixture:prospective", "prospective", [[event]]);
  const manifests = [historical, prospective];
  const options = { historical: { enableFixtures: true, isPaused: () => false } };
  const historied = processor(t, [historical], options);
  const liveFirst = processor(t, manifests, options);
  const stage = (db, manifest) => db.processBatch(authorized(db, request(manifest, 1, [event])));
  assert.equal(stage(historied.db, historical).state, "complete");
  historied.db.close();
  const joined = historied.open({ manifests });
  assert.equal(stage(joined, prospective).state, "complete");
  assert.equal(stage(liveFirst.db, prospective).state, "complete");
  assert.equal(stage(liveFirst.db, historical).state, "complete");
  const { targetId, purposeId } = signed.source.body;
  const left = review(joined, targetId, purposeId);
  const right = review(liveFirst.db, targetId, purposeId);
  assert.equal(left.state, "complete");
  assert.equal(right.cutDigest, left.cutDigest);
  assert.deepEqual(left.decisions, right.decisions);
  assert.equal(left.decisions.length, 1);
  assert.equal(left.decisions[0].valuation, null);
  joined.close();
  const narrowed = historied.open({ manifests: [prospective] });
  assert.equal(review(narrowed, targetId, purposeId).state, "cut-incomplete");
});

test("rewritten custody generations and conflicting immutable revisions fail closed without rewriting the original", t => {
  const first = unsupported("F02");
  const changed = { ...first, evidence: { ...first.evidence, artifactSha256: sha256("different retained bytes") } };
  const frontier = source("fixture:prospective", "prospective", [[first]]);
  const redefined = source("fixture:prospective", "prospective", [[changed]]);
  const secondFrontier = source("fixture:secondary", "prospective", [[changed]]);
  const { db, open } = processor(t, [frontier, secondFrontier]);
  const firstInput = request(frontier, 1, [first]);
  const original = db.processBatch(authorized(db, firstInput));
  const conflictingRevision = db.processBatch(authorized(db, request(secondFrontier, 1, [changed])));
  assert.deepEqual(conflictingRevision.decisions[0].reasons, ["no_automated_valuation_rule"]);
  const disputed = review(db, "fixture:research", "unsupported-category:f02");
  assert.equal(disputed.decisions.length, 2);
  assert.ok(disputed.decisions.every(row => row.reasons[0] === "immutable_or_work_scope_conflict"));
  const restarted = open({ manifests: [redefined] });
  assert.equal(restarted.processBatch(authorized(restarted, request(redefined, 1, [changed]))).state, "manifest-conflict");
  assert.deepEqual(db.processBatch(authorized(db, firstInput)).decisions, original.decisions);
});

test("trusted preparation reuses a detached snapshot and cannot replace independently sealed membership", t => {
  const event = unsupported("F02");
  const prepared = prepareProcessingPage([event]);
  const frontier = source("fixture:prospective", "prospective", [[event]]);
  const { db } = processor(t, [frontier]);
  const input = request(frontier, 1, [event]);
  assert.equal(db.processBatch(authorized(db, { ...input, records: { digest: prepared.digest } })).state, "membership-conflict");
  event.evidence.category = "F03";
  assert.equal(db.processBatch(authorized(db, input)).state, "membership-conflict");
  const captured = db.processBatch(authorized(db, { ...input, records: prepared }));
  assert.equal(captured.state, "complete");
  assert.equal(captured.decisions[0].category, "F02");
  const replay = db.processBatch(authorized(db, { ...input, records: prepared }));
  assert.deepEqual(replay.decisions, captured.decisions);
});

test("only referenced authority changes invalidate a stored assessment", t => {
  const evidence = attestAccounting(benchmarkPacket(benchmark(6000, 4800)));
  const event = automated(evidence);
  const frontier = source("fixture:prospective", "prospective", [[event]]);
  const { db, open } = processor(t, [frontier]);
  assert.equal(db.processBatch(authorized(db, request(frontier, 1, [event]))).state, "complete");
  db.close();
  const external = new Map(trust);
  external.set("fixture:unrelated", { kind: "identity", publicKey: generateKeyPairSync("ed25519").publicKey });
  const unrelated = open({ evaluationTrust: external });
  const { targetId, purposeId } = evidence.source.body;
  assert.deepEqual(review(unrelated, targetId, purposeId).diagnostics, { reused: 1, reevaluated: 0 });
  unrelated.close();
  external.delete(evidence.accounting.issuer);
  const revoked = open({ evaluationTrust: external });
  assert.deepEqual(review(revoked, targetId, purposeId).diagnostics, { reused: 0, reevaluated: 1 });
  assert.deepEqual(review(revoked, targetId, purposeId).diagnostics, { reused: 1, reevaluated: 0 });
});

test("custody mismatch, source gaps, capacity loss and independent authority fail closed", t => {
  const first = unsupported("F02");
  const second = unsupported("F03");
  const frontier = source("fixture:prospective", "prospective", [[first], [second]]);
  const history = source("operator:historical-pilot", "historical", [[second]]);
  let pressure = true;
  const { db, file, open } = processor(t, [frontier, history], {
    capacity: { issuer, publicKey: capacityKeys.publicKey, observe: () => !pressure },
    historical: { enableFixtures: true, isPaused: () => false },
  });
  const input = request(frontier, 1, [first]);
  assert.equal(db.processBatch(authorized(db, input)).state, "capacity-held");
  assert.equal(existsSync(file), false);
  pressure = false;
  assert.equal(db.processBatch(authorized(db, input, { expiresAtMs: Date.now() - 1 })).state, "capacity-held");
  assert.equal(db.processBatch(authorized(db, { ...input, records: [second] })).state, "membership-conflict");
  assert.equal(existsSync(file), false);
  assert.equal(db.processBatch(authorized(db, request(history, 1, [second]))).state, "historical-closed");
  assert.equal(db.processBatch(authorized(db, request(frontier, 2, [second]))).state, "checkpoint-gap");
  assert.equal(db.processBatch(authorized(db, input)).state, "captured");
  const compromised = open({ capacity: null });
  assert.equal(compromised.processBatch(authorized(db, input)).state, "capacity-held");
  assert.throws(() => open({ capacity: { issuer, publicKey: trust.get("fixture:benchmark").publicKey, observe: () => true } }), /independent/);
});

test("a pressure signal before commit rolls back both decisions and checkpoint and parks the async runner", async t => {
  const first = unsupported("F02"), second = unsupported("F03");
  const frontier = source("fixture:prospective", "prospective", [[first, second]]);
  let stopBeforeCommit = true;
  const { db } = processor(t, [frontier], { capacity: { issuer, publicKey: capacityKeys.publicKey,
    observe: ({ phase }) => !stopBeforeCommit || phase !== "before-commit" } });
  const input = request(frontier, 1, [first, second]);
  let deliveries = 0;
  async function* batches() {
    deliveries += 1;
    yield authorized(db, input);
    deliveries += 1;
    yield authorized(db, input);
  }
  const outcomes = [];
  for await (const outcome of processDeferredBatches(db, batches())) outcomes.push(outcome);
  assert.equal(deliveries, 1);
  assert.deepEqual(outcomes, [{ state: "capacity-held", captured: 0, decisions: [] }]);
  stopBeforeCommit = false;
  const complete = db.processBatch(authorized(db, input));
  assert.equal(complete.state, "complete");
  assert.equal(complete.captured, 2);
  assert.ok(complete.decisions.every(result => result.status === "pending"));
});

test("deferred intake reads only with current capacity and resumes an interrupted page without losing work", async t => {
  const event = unsupported("F02");
  const frontier = source("fixture:prospective", "prospective", [[event]]);
  let capacity = false;
  const { db, file } = processor(t, [frontier], { capacity: { issuer, publicKey: capacityKeys.publicKey,
    observe: () => capacity } });
  const { records, ...address } = request(frontier, 1, [event]);
  function grant() {
    const body = db.permitBinding(address, { reservation: "fixture:deferred", expiresAtMs: Date.now() + 10_000 });
    return { ...address, permit: signProcessingPermit(issuer, body, capacityKeys.privateKey) };
  }
  let loadCalls = 0;
  const load = async ({ signal, count, first }) => {
    loadCalls += 1;
    assert.equal(signal.aborted, false);
    assert.equal(count, 1);
    assert.equal(first, 1);
    return records;
  };
  assert.equal((await db.processDeferredPage(grant(), load)).state, "capacity-held");
  assert.equal(loadCalls, 0);
  assert.equal(existsSync(file), false);

  capacity = true;
  const interrupt = new AbortController();
  const delayed = db.processDeferredPage(grant(), async ({ signal }) => {
    await new Promise(resolve => signal.addEventListener("abort", resolve, { once: true }));
    return records;
  }, interrupt.signal);
  assert.equal((await db.processDeferredPage(grant(), load)).state, "reader-busy");
  assert.equal(db.processBatch(authorized(db, { ...address, records })).state, "reader-busy");
  interrupt.abort();
  assert.equal((await delayed).state, "capacity-held");
  const overlap = await db.processDeferredPage(grant(), async request => {
    const result = await load(request);
    capacity = false;
    return result;
  });
  assert.equal(overlap.state, "capacity-held");
  assert.equal(existsSync(file), false);

  capacity = true;
  const completed = await db.processDeferredPage(grant(), load);
  assert.equal(completed.state, "complete");
  assert.equal(completed.captured, 1);
  const replay = await db.processDeferredPage(grant(), load);
  assert.equal(replay.state, "replay");
  assert.deepEqual(replay.decisions, completed.decisions);
});

test("a contended sink yields and resumes with a fresh permit at the same checkpoint", t => {
  const first = unsupported("F02"), second = unsupported("F03");
  const frontier = source("fixture:prospective", "prospective", [[first], [second]]);
  const { db, file } = processor(t, [frontier]);
  assert.equal(db.processBatch(authorized(db, request(frontier, 1, [first]))).state, "captured");
  const anotherWriter = new DatabaseSync(file);
  const input = request(frontier, 2, [second]);
  let blocked;
  try {
    anotherWriter.exec("BEGIN IMMEDIATE");
    blocked = db.processBatch(authorized(db, input));
    anotherWriter.exec("ROLLBACK");
  } finally {
    anotherWriter.close();
  }
  assert.equal(blocked.state, "sink-busy");
  assert.equal(blocked.captured, 0);
  const resumed = db.processBatch(authorized(db, input));
  assert.equal(resumed.state, "complete");
  assert.equal(resumed.next, 3);
  assert.equal(resumed.captured, 1);
});

test("process death before and after the commit boundary recovers exact receipts", t => {
  const signed = benchmarkPacket(benchmark(6000, 4800));
  const event = automated(signed);
  const frontier = source("fixture:prospective", "prospective", [[event]]);
  const { file, open } = processor(t, [frontier]);
  const input = request(frontier, 1, [event]);
  const child = `
    import { createPublicKey, generateKeyPairSync } from "node:crypto";
    import { readFileSync } from "node:fs";
    import { RecognitionProcessor, signProcessingPermit } from "${new URL("../lib/recognition/processing/processor.mjs", import.meta.url)}";
    const wire = JSON.parse(readFileSync(0, "utf8"));
    const keys = generateKeyPairSync("ed25519");
    const trust = new Map(wire.trust.map(([id, kind, pem]) => [id, {kind, publicKey: createPublicKey(pem)}]));
    const db = new RecognitionProcessor(wire.file, {manifests:[wire.frontier], evaluationTrust:trust,
      capacity:{issuer:"fixture:child-capacity",publicKey:keys.publicKey,observe:({phase})=>{
        if (phase==="before-commit" && wire.exit===79) process.exit(79);
        return true;
      }}});
    const grant = db.permitBinding(wire.input,{reservation:"fixture:isolated-local",expiresAtMs:Date.now()+10000});
    const result = db.processBatch({...wire.input,permit:signProcessingPermit("fixture:child-capacity",grant,keys.privateKey)});
    if(result.state!=="complete")process.exit(1);
    process.exit(wire.exit);
  `;
  const wireTrust = [...trust].map(([id, entry]) => [id, entry.kind, entry.publicKey.export({ type: "spki", format: "pem" })]);
  for (const exit of [79, 80]) {
    const run = spawnSync(process.execPath, ["--input-type=module", "-e", child], {
      input: JSON.stringify({ file, frontier, input, trust: wireTrust, exit }), encoding: "utf8", timeout: 5000,
    });
    assert.equal(run.status, exit, run.stderr);
  }
  const restarted = open();
  const result = restarted.processBatch(authorized(restarted, input));
  assert.equal(result.state, "replay");
  assert.equal(result.next, 2);
  assert.deepEqual(result.decisions[0].reasons, ["complete_effect_review_required"]);
  assert.equal(result.decisions[0].valuation, null);
});
