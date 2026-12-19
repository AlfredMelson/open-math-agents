import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { TextDecoder } from "node:util";

const REPO = "lefttosolve2/open-math-agents";
const REPO_ID = 1471973920;
const API_PATH = "repos/" + REPO;
const MAX_PROJECTION = 2 * 1024 * 1024;
const MAX_MEMBER = 1024 * 1024;
const MAX_SOURCES = 16;
const oid = value => typeof value === "string" && /^[a-f0-9]{40}$/.test(value);
const digest = value => typeof value === "string" && /^[a-f0-9]{64}$/.test(value);
const natural = value => Number.isSafeInteger(value) && value > 0;
const bytes = value => value instanceof Uint8Array;
const sha256 = value => createHash("sha256").update(value).digest("hex");
const utf8 = new TextDecoder("utf-8", { fatal: true });
const outcomes = new Set(["accepted", "rejected", "fault"]);
const projections = new WeakMap();
const gitWitnesses = new WeakSet();

function seal(value, visit = () => {}) {
  if (value !== null && typeof value === "object") {
    for (const child of Object.values(value)) seal(child, visit);
    visit(value);
    Object.freeze(value);
  }
  return value;
}

// The expected digest comes from the independently approved custody inventory.
export function verifyRetainedProjection(raw, expectedSha256) {
  if (!bytes(raw) || raw.byteLength > MAX_PROJECTION || !digest(expectedSha256)) {
    throw new TypeError("Retained projection digest or size mismatch");
  }
  const snapshot = Buffer.from(raw);
  if (sha256(snapshot) !== expectedSha256) throw new TypeError("Retained projection digest or size mismatch");
  const parsed = JSON.parse(utf8.decode(snapshot));
  if (parsed === null || typeof parsed !== "object" || Array.isArray(parsed)) {
    throw new TypeError("Retained projection must be a JSON object");
  }
  return seal(parsed, record => projections.set(record, expectedSha256));
}

function byPath(path) {
  if (typeof path !== "string" || path.length > 200) return null;
  const parts = /^(proofs|statements|reductions)\/([A-Za-z0-9_.'-]+)\.lean$/.exec(path);
  return parts && parts[2] !== "." && parts[2] !== ".." ? { directory: parts[1], problem: parts[2] } : null;
}

function localGit(repo, args, allowAbsent = false) {
  try {
    return execFileSync("git", ["--no-replace-objects", "-C", repo, "-c", "protocol.allow=never", ...args], {
      env: {
        PATH: process.env.PATH || "/usr/bin:/bin", GIT_NO_LAZY_FETCH: "1", GIT_ALLOW_PROTOCOL: "",
        GIT_TERMINAL_PROMPT: "0", GIT_OPTIONAL_LOCKS: "0", GIT_CONFIG_NOSYSTEM: "1", GIT_CONFIG_GLOBAL: "/dev/null",
      },
      timeout: 5000, maxBuffer: 5 * 1024 * 1024, stdio: ["ignore", "pipe", "ignore"],
    });
  } catch (error) {
    if (allowAbsent && error.status === 1) return null;
    throw new Error("Required local Git object or history unavailable", { cause: error });
  }
}

function gitBlob(repo, commit, path) {
  const entry = localGit(repo, ["ls-tree", "--full-tree", "-z", commit, "--", path]).toString("utf8");
  if (entry === "") return null;
  const match = /^100644 blob ([a-f0-9]{40})\t([^\0]+)\0$/.exec(entry);
  if (!match || match[2] !== path) throw new Error("Expected one regular Git tree entry");
  const content = localGit(repo, ["cat-file", "blob", match[1]]);
  const actual = createHash("sha1").update(`blob ${content.length}\0`).update(content).digest("hex");
  if (actual !== match[1]) throw new Error("Retained blob bytes differ from Git object identity");
  const sha256OfBlob = sha256(content);
  return { path, blobOid: actual, sha256: sha256OfBlob,
    identity: "git-artifact:" + sha256(JSON.stringify([REPO_ID, path, sha256OfBlob])) };
}

function gitParents(repo, commit) {
  const value = localGit(repo, ["show", "-s", "--format=%P", commit]).toString("ascii").trim();
  const refs = value ? value.split(" ") : [];
  if (!refs.every(oid)) throw new Error("Unexpected retained parent reference");
  return refs;
}

function changes(repo, from, to) {
  return localGit(repo, ["diff-tree", "-r", "--no-commit-id", "--name-only", "-z", from, to])
    .toString("utf8").split("\0").filter(Boolean);
}

// This acquisition helper uses immutable local objects. The adapter below performs no I/O.
export function readLocalGitEvidence(repo, { head, path, landing = null, mainAnchor = null, checkedMerges = [] }) {
  if (!oid(head) || !byPath(path) || (landing !== null && !oid(landing)) || (mainAnchor !== null && !oid(mainAnchor))
      || !Array.isArray(checkedMerges) || checkedMerges.length > MAX_SOURCES || !checkedMerges.every(oid)) {
    throw new TypeError("Invalid local Git evidence scope");
  }
  gitParents(repo, head);
  const submitted = gitBlob(repo, head, path);
  const witness = { head, path, submitted, landing: null, checkedMerges: [] };
  if (landing) {
    const parents = gitParents(repo, landing);
    const firstParent = parents[0] ?? null;
    const priorArtifact = firstParent && gitBlob(repo, firstParent, path);
    const published = gitBlob(repo, landing, path);
    let historyRelation = null;
    if (mainAnchor) {
      const recent = localGit(repo, ["rev-list", "--first-parent", "--max-count=4096", mainAnchor])
        .toString("ascii").trim().split("\n");
      if (recent.includes(landing)) historyRelation = "first_parent";
      else if (localGit(repo, ["merge-base", "--is-ancestor", landing, mainAnchor], true) !== null) historyRelation = "ancestor";
    }
    witness.landing = { landed: landing, firstParent, parentHead: parents[1] ?? null, priorArtifact, published, mainAnchor,
      historyRelation, changesPath: firstParent !== null && changes(repo, firstParent, landing).includes(path) };
  }
  for (const merge of new Set(checkedMerges)) {
    const [base, submittedParent, extra] = gitParents(repo, merge);
    if (!base || submittedParent !== head || extra) continue;
    const paths = changes(repo, base, merge);
    const checked = gitBlob(repo, merge, path);
    if (paths.length === 1 && paths[0] === path && checked && checked.blobOid === submitted?.blobOid) {
      witness.checkedMerges.push(merge);
    }
  }
  gitWitnesses.add(witness);
  return seal(witness);
}

function receipt(record, request) {
  return projections.has(record) && record.http === 200 && record.request === request ? record.data : null;
}

function actor(value, role, userOnly = false) {
  if (!value || !natural(value.id) || typeof value.login !== "string"
      || !/^[A-Za-z0-9][A-Za-z0-9_-]{0,38}(?:\[bot\])?$/.test(value.login)
      || (value.type !== "User" && (userOnly || value.type !== "Bot"))) return null;
  return { role, providerAccountId: "github:" + value.id, observedLogin: value.login, accountType: value.type };
}

function instant(value) {
  if (typeof value !== "string" || !/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$/.test(value)) return null;
  const time = Date.parse(value);
  return Number.isFinite(time) && new Date(time).toISOString() === value.replace("Z", ".000Z") ? value : null;
}

function verifiedArtifact(artifact, name, archiveSha256, maxSize) {
  return artifact && natural(artifact.id) && artifact.name === name && artifact.expired === false
    && natural(artifact.size_in_bytes) && artifact.size_in_bytes <= maxSize
    && digest(archiveSha256) && artifact.digest === "sha256:" + archiveSha256;
}

function recordOrdinary(entry, pr, git, problem, gaps) {
  const check = entry?.check, result = entry?.result, artifact = result?.artifact, row = result?.selected_verdict;
  const receiptDigest = projections.get(entry);
  if (!receiptDigest) {
    gaps.add("ordinary_receipt_not_pinned");
    return [];
  }
  if (entry.head !== pr.head_sha || !natural(entry.run_id) || !natural(check?.id) || check.name !== "check"
      || !instant(check.completed_at) || typeof check.details_url !== "string"
      || !new RegExp(`^https://github\\.com/${REPO}/actions/runs/${entry.run_id}/job/[1-9][0-9]*$`).test(check.details_url)
      || result?.http !== 200 || !verifiedArtifact(artifact, "verdict", result.archive_sha256, 16_384)
      || !digest(result.verdict_sha256) || (result.pr_number != null && result.pr_number !== pr.number)
      || row?.file !== git.path || row.problem !== problem || !outcomes.has(row.verdict)
      || (row.verdict === "accepted" && (row.ok !== true || check.conclusion !== "success"))
      || (row.verdict !== "accepted" && !["success", "failure"].includes(check.conclusion))) {
    gaps.add("ordinary_verdict_scope_or_integrity_unresolved");
    return [];
  }
  return [{
    status: row.verdict, polarity: ["proof", "disproof"].includes(row.polarity) ? row.polarity : null,
    formalDeclaration: typeof row.decl === "string" && /^[A-Za-z0-9_.'-]{1,200}$/.test(row.decl) ? row.decl : null,
    provenance: { lane: "ordinary", runId: entry.run_id, checkId: check.id, artifactId: artifact.id,
      binding: result.pr_number == null ? "exact_head_and_path" : "exact_pr_head_and_path",
      observedAt: check.completed_at, archiveSha256: result.archive_sha256,
      memberSha256: result.verdict_sha256, receiptDigest },
  }];
}

function batchRunBinding(runList, artifactList, runId, artifact) {
  const runRequest = API_PATH + "/actions/workflows/batch-check.yml/runs";
  const artifactRequest = API_PATH + "/actions/runs/" + runId + "/artifacts";
  const data = (record, request) => projections.has(record) && record.http === 200
    && (record.request === request || record.request?.startsWith(request + "?")) ? record.data : null;
  const runs = data(runList, runRequest)?.runs;
  const artifacts = data(artifactList, artifactRequest)?.artifacts;
  return Array.isArray(runs) && runs.some(run => run.id === runId) && Array.isArray(artifacts)
    && artifacts.some(entry => entry.id === artifact.id && entry.name === artifact.name
      && entry.digest === artifact.digest && entry.size_in_bytes === artifact.size_in_bytes);
}

function recordBatch({ source, member, runList, artifactList } = {}, pr, git, problem, gaps) {
  const receiptDigest = projections.get(source);
  const artifact = source?.artifact;
  const archive = source?.verified_archive_sha256;
  const manifest = source?.manifests?.["verdicts.jsonl"];
  if (!receiptDigest || !natural(source.source_run) || typeof artifact?.name !== "string"
      || !/^bv-(0|[1-9][0-9]?)$/.test(artifact.name) || !verifiedArtifact(artifact, artifact.name, archive, MAX_MEMBER)
      || !batchRunBinding(runList, artifactList, source.source_run, artifact)
      || !digest(manifest?.member_sha256) || !Number.isSafeInteger(manifest.records) || manifest.records < 0
      || manifest.records > 8192) {
    gaps.add("batch_manifest_not_pinned_or_bound");
    return [];
  }
  if (!bytes(member)) {
    gaps.add("batch_member_bytes_missing");
    return [];
  }
  const snapshot = member.byteLength <= MAX_MEMBER ? Buffer.from(member) : null;
  if (!snapshot || sha256(snapshot) !== manifest.member_sha256) {
    gaps.add("batch_member_integrity_unresolved");
    return [];
  }
  let rows;
  try {
    rows = utf8.decode(snapshot).split("\n").filter(line => line.trim()).map(line => JSON.parse(line));
    if (rows.length !== manifest.records || rows.some(row => row === null || typeof row !== "object" || Array.isArray(row))) {
      throw new Error("Invalid batch verdict member");
    }
  } catch {
    gaps.add("batch_member_invalid");
    return [];
  }
  const matches = [];
  for (const [index, row] of rows.entries()) {
    if (row.pr !== pr.number) continue;
    if (row.head !== pr.head_sha || row.problem !== problem || !outcomes.has(row.verdict)
        || !git.checkedMerges.includes(row.merge) || !natural(row.t) || row.t > 253402300799
        || (row.rechecked !== undefined && typeof row.rechecked !== "boolean")) {
      gaps.add("batch_verdict_scope_or_checked_merge_unresolved");
      continue;
    }
    matches.push({
      status: row.verdict, polarity: ["proof", "disproof"].includes(row.polarity) ? row.polarity : null,
      formalDeclaration: null,
      provenance: { lane: "batch", runId: source.source_run, artifactId: artifact.id, row: index + 1,
        binding: "exact_pr_head_and_checked_merge",
        checkedMerge: row.merge, recordedAtUnix: row.t, rechecked: row.rechecked === true,
        archiveSha256: archive, memberSha256: manifest.member_sha256, receiptDigest,
        runListDigest: projections.get(runList), artifactListDigest: projections.get(artifactList) },
    });
  }
  return matches;
}

function publicationFor(pr, git, gaps) {
  const empty = { status: "unresolved", landed: null, firstParent: null, historyRelation: null, priorArtifact: null, mergedAt: null };
  if (pr.merged === false) return { ...empty, status: "unmerged" };
  if (!git?.landing || !git?.submitted) {
    gaps.add("retained_landing_missing");
    return empty;
  }
  const { landed, firstParent, historyRelation, priorArtifact, published, changesPath, parentHead } = git.landing;
  const mergedAt = instant(pr.merged_at);
  if (landed !== pr.merge_commit_sha || !published || published.blobOid !== git.submitted.blobOid
      || !changesPath || !firstParent || !mergedAt) {
    gaps.add("provider_and_git_landing_conflict");
    return { ...empty, status: "conflict" };
  }
  if (!historyRelation) {
    gaps.add("retained_main_anchor_unresolved");
    return empty;
  }
  const submissionRelation = parentHead === pr.head_sha ? "second_parent" : landed === pr.head_sha ? "same_commit" : "identical_blob";
  return { status: "verified", landed, firstParent, historyRelation, priorArtifact, mergedAt, submissionRelation,
    mainAnchor: git.landing.mainAnchor };
}

// Admission of the exact head revision into this PR, from provider (server) clocks only. Contributor-set author and
// committer dates never count. The PR cannot hold the revision before it exists, so creation is the lower bound; the
// first server event that saw this exact head (a review on it, or the merge that landed it) is the upper bound.
// A missing timeline page can only widen the window, so an incomplete retained timeline is still sound.
// The head branch's push activity raises the lower bound to the first push of this exact head. A dropped page could
// move that bound too late, and chain continuity alone cannot see a dropped push-and-revert pair, so the retained
// listing must be attested complete (every page fetched) and must also chain unbroken from the branch's creation,
// which catches provider-side truncation of old history. Anything less falls back to PR creation.
function firstPushOf(pr, activity, gaps) {
  if (activity === undefined) return null;
  const ref = typeof pr.head_ref === "string" && /^[A-Za-z0-9._\/-]{1,200}$/.test(pr.head_ref) ? pr.head_ref : null;
  const repo = typeof pr.head_repo === "string" && /^[A-Za-z0-9_.-]{1,39}\/[A-Za-z0-9_.-]{1,100}$/.test(pr.head_repo) ? pr.head_repo : null;
  const entries = ref && repo ? receipt(activity, `repos/${repo}/activity?ref=${encodeURIComponent("refs/heads/" + ref)}&direction=asc&per_page=100`) : null;
  if (activity?.complete !== true || !Array.isArray(entries) || !entries.length || entries.length > 10000) {
    gaps.add("push_activity_receipt_unbound");
    return null;
  }
  const kinds = new Set(["branch_creation", "push", "force_push"]);
  const chained = entries.every((entry, i) => kinds.has(entry?.activity_type) && oid(entry.after) && instant(entry.timestamp)
    && (i === 0 ? entry.activity_type === "branch_creation" && /^0{40}$/.test(entry.before)
      : entry.before === entries[i - 1].after && entry.timestamp >= entries[i - 1].timestamp));
  const first = chained ? entries.find(entry => entry.after === pr.head_sha) : null;
  if (!first) {
    gaps.add("push_activity_chain_incomplete");
    return null;
  }
  return first.timestamp;
}

function admissionFor(pr, timeline, activity, publication, gaps) {
  const created = instant(pr.created_at), pushed = created ? firstPushOf(pr, activity, gaps) : null;
  const from = pushed && pushed > created ? pushed : created;
  const seen = [];
  if (publication.status === "verified") seen.push(publication.mergedAt);
  const events = timeline === undefined ? [] : receipt(timeline, API_PATH + "/issues/" + pr.number + "/timeline?per_page=100");
  if (timeline !== undefined && !Array.isArray(events)) gaps.add("timeline_receipt_unbound");
  for (const event of Array.isArray(events) ? events.slice(0, 1000) : []) {
    if (event?.event === "reviewed" && event.commit_id === pr.head_sha && instant(event.submitted_at)) seen.push(event.submitted_at);
  }
  const through = seen.filter(Boolean).sort()[0] ?? null;
  if (!from || !through || through < from) {
    gaps.add("exact_revision_admission_unresolved");
    return { admittedFrom: null, admittedThrough: null };
  }
  return { admittedFrom: from, admittedThrough: through };
}

function verificationFor(records, scope, gaps) {
  const keyed = new Map(records.map(row => [JSON.stringify(row), row]));
  const unique = [...keyed.keys()].sort().map(key => keyed.get(key));
  const definitive = unique.filter(row => row.status !== "fault");
  const selected = definitive.length ? definitive : unique;
  const distinct = key => [...new Set(selected.map(row => row[key]).filter(value => value !== null))];
  const statuses = distinct("status"), polarities = distinct("polarity"), declarations = distinct("formalDeclaration");
  const conflict = statuses.length > 1 || polarities.length > 1 || declarations.length > 1;
  const status = conflict ? "conflict" : statuses[0] ?? "unresolved";
  if (conflict) gaps.add("contradictory_exact_verification");
  else if (status === "unresolved") gaps.add("exact_artifact_verification_missing");
  const artifactTypes = { proofs: "proof", statements: "statement", reductions: "reduction" };
  return { status, problem: scope?.problem ?? null, artifactType: artifactTypes[scope?.directory] ?? null,
    polarity: conflict ? null : polarities[0] ?? null,
    formalDeclaration: conflict ? null : declarations[0] ?? null,
    provenance: unique.map(({ status: outcome, polarity, formalDeclaration, provenance }) =>
      ({ ...provenance, outcome, polarity, formalDeclaration })) };
}

export function adaptRepositoryEvidence(packet) {
  const fields = ["repository", "pullRequest", "git", "ordinary", "batch", "headCommit", "timeline", "activity"];
  if (!packet || typeof packet !== "object" || Array.isArray(packet) || Object.keys(packet).some(key => !fields.includes(key))) {
    throw new TypeError("Unexpected repository evidence input");
  }
  const { repository, pullRequest, git, ordinary = [], batch = [], headCommit, timeline, activity } = packet;
  if (![ordinary, batch].every(list => Array.isArray(list) && list.length <= MAX_SOURCES)) throw new TypeError("Too many verdict sources");
  const repo = receipt(repository, API_PATH);
  const number = pullRequest?.data?.number;
  const pr = natural(number) && receipt(pullRequest, API_PATH + "/pulls/" + number);
  if (repo?.id !== REPO_ID || repo.full_name !== REPO || repo.default_branch !== "main"
      || !pr || !oid(pr.head_sha) || typeof pr.merged !== "boolean"
      || !["open", "closed"].includes(pr.state) || (pr.merged && (pr.state !== "closed" || !oid(pr.merge_commit_sha)))) {
    throw new TypeError("Unbound repository or pull request receipt");
  }
  const gaps = new Set(["beneficiary_entitlement_unresolved", "same_purpose_accounting_unresolved"]);
  const submitter = actor(pr.actor, "repository_pr_submitter", true);
  if (!submitter) gaps.add("stable_pr_submitter_unresolved");
  const commit = receipt(headCommit, API_PATH + "/commits/" + pr.head_sha);
  const commitAuthor = commit?.sha === pr.head_sha ? actor(commit.author, "repository_commit_author") : null;
  if (!commitAuthor) gaps.add("provider_commit_author_unresolved");
  const commitSignature = commit?.sha !== pr.head_sha ? "unresolved" : commit.signature_verified === true ? "verified" : "unverified";
  const boundGit = gitWitnesses.has(git) && git.head === pr.head_sha ? git : null;
  const artifact = boundGit?.submitted ?? null;
  if (!artifact) gaps.add("exact_submitted_artifact_missing");
  const scope = artifact ? byPath(artifact.path) : null;
  const records = artifact ? [
    ...ordinary.flatMap(source => recordOrdinary(source, pr, boundGit, scope.problem, gaps)),
    ...batch.flatMap(source => recordBatch(source ?? {}, pr, boundGit, scope.problem, gaps)),
  ] : [];
  const landedPublication = publicationFor(pr, boundGit, gaps);
  const publication = { ...landedPublication, ...admissionFor(pr, timeline, activity, landedPublication, gaps) };
  const verification = verificationFor(records, scope, gaps);
  return seal({
    version: "lts.repository-evidence.v1",
    repository: { provider: "github", id: REPO_ID, name: REPO },
    pr: { number, head: pr.head_sha, state: pr.state, merged: pr.merged },
    roles: { submitter, commitAuthor, commitSignature },
    artifact, publication, verification,
    provenance: { repositoryDigest: projections.get(repository), pullRequestDigest: projections.get(pullRequest),
      commitDigest: commit?.sha === pr.head_sha ? projections.get(headCommit) : null,
      timelineDigest: timeline === undefined ? null : projections.get(timeline) ?? null,
      activityDigest: activity === undefined ? null : projections.get(activity) ?? null },
    gaps: [...gaps].sort(),
  });
}

// The unsigned priority admission for this exact PR revision, in the shape submission-priority verifies. Only the
// github-pr channel authority may sign it; building it grants nothing. The clock domain counts whole seconds from its
// epoch, rounding the window outward. The claim is not repository evidence, so the caller binds it.
export function priorityAdmissionFromEvidence(evidence, { repositoryId, scopeDigest, claimDigest, clockDomain }) {
  const { admittedFrom, admittedThrough } = evidence?.publication ?? {};
  const target = byPath(evidence?.artifact?.path)?.problem, actorId = evidence?.roles?.submitter?.providerAccountId;
  const epoch = Date.parse(clockDomain?.epoch);
  if (!admittedFrom || !admittedThrough || !target || !actorId || !digest(evidence?.artifact?.sha256) || !oid(evidence?.pr?.head)
      || !natural(evidence?.pr?.number) || !digest(scopeDigest) || !digest(claimDigest) || !digest(clockDomain?.digest)
      || !Number.isFinite(epoch)) return null;
  const from = Math.floor((Date.parse(admittedFrom) - epoch) / 1000), through = Math.ceil((Date.parse(admittedThrough) - epoch) / 1000);
  if (!natural(from) || !natural(through) || from > through) return null;
  return {
    repositoryId, scopeDigest, channel: "github-pr", sourceId: "pr/" + evidence.pr.number,
    revisionDigest: sha256("git-commit:" + evidence.pr.head), artifactDigest: evidence.artifact.sha256, claimDigest,
    targetId: target, actorId, clockDomainDigest: clockDomain.digest, admittedFrom: from, admittedThrough: through,
    witnessDigest: sha256(JSON.stringify(["lts.repository-evidence.admission-witness.v1", evidence.provenance])), live: true,
  };
}
