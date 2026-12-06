// Offline acquisition diagnostic. Fixture construction is outside the measured sections.
import assert from "node:assert/strict";
import childProcess from "node:child_process";
import crypto from "node:crypto";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { syncBuiltinESMExports } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { TextDecoder } from "node:util";

let active;
const execFileSync = childProcess.execFileSync;
const createHash = crypto.createHash;
const parse = JSON.parse;
const decode = TextDecoder.prototype.decode;
childProcess.execFileSync = function (...args) {
  const started = performance.now();
  const out = execFileSync(...args);
  if (active) {
    active.gitLaunches++;
    active.gitWallMs += performance.now() - started;
    active.gitOutputBytes += Buffer.byteLength(out);
  }
  return out;
};
crypto.createHash = function (...args) {
  if (active) active.hashes++;
  return createHash(...args);
};
JSON.parse = function (...args) {
  if (active) active.jsonParses++;
  return parse(...args);
};
TextDecoder.prototype.decode = function (...args) {
  if (active) {
    active.decodes++;
    active.decodedBytes += args[0]?.byteLength ?? 0;
  }
  return decode.apply(this, args);
};
syncBuiltinESMExports();
const reference = "ffe9f2939fbf0b8b7ad8d763567e9289ba4bbc58";
const baseline = process.argv[2] === "--baseline";
if (process.argv.length !== (baseline ? 3 : 2)) throw new Error("Use no arguments or --baseline");
function baselineModule() {
  const source = execFileSync("git", ["--no-replace-objects", "show", `${reference}:lib/recognition/implementation/repository-evidence.mjs`], {
    env: { PATH: process.env.PATH || "/usr/bin:/bin", GIT_NO_LAZY_FETCH: "1", GIT_ALLOW_PROTOCOL: "", GIT_TERMINAL_PROMPT: "0" },
  });
  return import("data:text/javascript;base64," + source.toString("base64"));
}
const { adaptRepositoryEvidence, readLocalGitEvidence, retainBatchMember, verifyRetainedProjection } =
  await (baseline ? baselineModule() : import("../../lib/recognition/implementation/repository-evidence.mjs"));

const fixedDate = "2026-12-01T10:00:00Z";
const api = "repos/lefttosolve2/open-math-agents";
const path = "proofs/fixture-target.lean";
const sha = value => createHash("sha256").update(value).digest("hex");
const pin = data => {
  const raw = Buffer.from(JSON.stringify(data));
  return verifyRetainedProjection(raw, sha(raw));
};
const receipt = (request, data) => pin({ request, http: 200, data });

function measure(name, operations, run) {
  const metrics = { gitLaunches: 0, gitWallMs: 0, gitOutputBytes: 0, hashes: 0, jsonParses: 0, decodes: 0, decodedBytes: 0 };
  const cpu = process.cpuUsage();
  const start = performance.now();
  active = metrics;
  try { run(); }
  finally { active = null; }
  const used = process.cpuUsage(cpu);
  console.log(JSON.stringify({ name, operations, wallMs: performance.now() - start,
    nodeCpuMs: (used.user + used.system) / 1000, processMaxRssKiB: process.resourceUsage().maxRSS, ...metrics }));
}

const directory = mkdtempSync(join(tmpdir(), "lts-repository-profile-"));
try {
  const git = (...args) => execFileSync("git", ["-C", directory, ...args], { env: {
    PATH: process.env.PATH || "/usr/bin:/bin", GIT_ALLOW_PROTOCOL: "", GIT_NO_LAZY_FETCH: "1",
    GIT_CONFIG_GLOBAL: "/dev/null", GIT_CONFIG_NOSYSTEM: "1", GIT_AUTHOR_NAME: "Offline profile",
    GIT_AUTHOR_EMAIL: "profile@example.invalid", GIT_COMMITTER_NAME: "Offline profile",
    GIT_COMMITTER_EMAIL: "profile@example.invalid", GIT_AUTHOR_DATE: fixedDate, GIT_COMMITTER_DATE: fixedDate,
  }, stdio: ["ignore", "pipe", "ignore"] }).toString("utf8").trim();
  git("init", "--object-format=sha1", "-b", "main");
  mkdirSync(join(directory, "proofs"));
  writeFileSync(join(directory, path), "Prior archived fixture\n");
  git("add", path);
  git("commit", "-m", "Prior");
  const base = git("rev-parse", "HEAD");
  git("switch", "-c", "submission");
  writeFileSync(join(directory, path), "Accepted archived fixture\n");
  git("commit", "-am", "Submitted");
  const head = git("rev-parse", "HEAD");
  git("switch", "main");
  git("merge", "--no-ff", "-m", "Published", "submission");
  const landing = git("rev-parse", "HEAD");
  const checkedMerge = git("commit-tree", git("rev-parse", "HEAD^{tree}"), "-p", base, "-p", head, "-m", "Retained check");
  const scope = { head, path, landing, mainAnchor: landing, checkedMerges: [checkedMerge] };
  let witness;
  measure("git-head-only-cold", 1, () => { assert.ok(readLocalGitEvidence(directory, { head, path }).submitted); });
  measure("git-publication-and-check-cold", 1, () => { witness = readLocalGitEvidence(directory, scope); });
  measure("git-publication-and-check-warm", 20, () => {
    for (let i = 0; i < 20; i++) assert.deepEqual(readLocalGitEvidence(directory, scope), witness);
  });
  assert.deepEqual(witness.checkedMerges, [checkedMerge]);
  const repository = receipt(api, { id: 1471973920, full_name: api.slice(6), default_branch: "main" });
  function input(number, source) {
    return { repository, git: witness, batch: [source], pullRequest: receipt(`${api}/pulls/${number}`, {
      number, head_sha: head, merge_commit_sha: landing, merged: true, state: "closed", merged_at: fixedDate,
      actor: { id: 7, login: "fixture-author", type: "User" },
    }) };
  }
  function batch(count, sequence) {
    const run = 555 + sequence;
    const member = Buffer.from(Array.from({ length: count }, (_, i) => JSON.stringify({ pr: i + 1, head, merge: checkedMerge,
      t: 1_796_000_000 + sequence, problem: "fixture-target", polarity: "proof", verdict: "accepted" })).join("\n") + "\n");
    const archive = sha(`fixture-archive-${sequence}`);
    const artifact = { id: 123, name: "bv-3", size_in_bytes: member.length, expired: false, digest: "sha256:" + archive };
    return { source: pin({ source_run: run, artifact, verified_archive_sha256: archive,
      manifests: { "verdicts.jsonl": { member_sha256: sha(member), records: count } } }), member,
    runList: receipt(api + "/actions/workflows/batch-check.yml/runs", { runs: [{ id: run }] }),
    artifactList: receipt(`${api}/actions/runs/${run}/artifacts`, { artifacts: [artifact] }) };
  }
  const single = batch(1, 0), shared = batch(4096, 1);
  const unique = Array.from({ length: 20 }, (_, i) => batch(256 + 16 * i, i + 2));
  console.log(JSON.stringify({ evaluatedSource: baseline ? reference : "worktree", fixture: { head, landing, checkedMerge, largeMemberBytes: shared.member.length,
    largeMemberSha256: sha(shared.member), cumulativeMembers: unique.length }, runtime: process.version,
  sizes: { single: single.member.length, cumulative: unique.reduce((sum, item) => sum + item.member.length, 0) } }));
  const oneInput = input(1, single), coldInput = input(1, shared);
  const warmInputs = Array.from({ length: 80 }, (_, i) => input(i * 43 + 1, shared));
  const uniqueInputs = unique.map((source, i) => input(i + 1, source));
  function accept(inputs) {
    for (const packet of inputs) assert.equal(adaptRepositoryEvidence(packet).verification.status, "accepted");
  }
  measure("batch-single-cold", 1, () => accept([oneInput]));
  measure("batch-4096-cold", 1, () => accept([coldInput]));
  measure("batch-4096-shared-raw", warmInputs.length, () => accept(warmInputs));
  measure("batch-cumulative-no-reuse", uniqueInputs.length, () => accept(uniqueInputs));
  if (retainBatchMember) {
    let retained;
    measure("batch-4096-retain-once", 1, () => { retained = retainBatchMember(shared.member); });
    const retainedInputs = warmInputs.map(packet => ({ ...packet, batch: [{ ...shared, member: retained }] }));
    measure("batch-4096-shared-retained", retainedInputs.length, () => accept(retainedInputs));
  }
  if (!baseline) {
    const pinned = await baselineModule();
    const pinnedWitness = pinned.readLocalGitEvidence(directory, scope);
    assert.deepEqual(witness, pinnedWitness);
    const verified = new WeakMap();
    function pinForBaseline(record) {
      if (!verified.has(record)) {
        const raw = Buffer.from(JSON.stringify(record));
        verified.set(record, pinned.verifyRetainedProjection(raw, sha(raw)));
      }
      return verified.get(record);
    }
    const observations = [oneInput, coldInput, ...warmInputs, ...uniqueInputs];
    for (const packet of observations) {
      const { source, member, artifactList, runList } = packet.batch[0];
      const baselinePacket = { repository: pinForBaseline(packet.repository), pullRequest: pinForBaseline(packet.pullRequest),
        git: pinnedWitness, batch: [{ source: pinForBaseline(source), member, artifactList: pinForBaseline(artifactList),
          runList: pinForBaseline(runList) }] };
      assert.deepEqual(adaptRepositoryEvidence(packet), pinned.adaptRepositoryEvidence(baselinePacket));
    }
    console.log(JSON.stringify({ differentialReference: reference, identicalGitWitnesses: 1, identicalEvidenceConclusions: observations.length }));
  }
} finally {
  rmSync(directory, { recursive: true, force: true });
}
