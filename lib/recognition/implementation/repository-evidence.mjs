import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { TextDecoder, types } from "node:util";

const REPO = "lefttosolve2/open-math-agents";
const REPO_ID = 1471973920;
const API_PATH = "repos/" + REPO;
const MAX_PROJECTION = 2 * 1024 * 1024;
const MAX_MEMBER = 1024 * 1024;
const MAX_MEMBER_ROWS = 8192;
const MAX_INDEXED_MEMBER_BYTES = 2 * MAX_MEMBER;
const MAX_INDEXED_MEMBER_ROWS = 2 * MAX_MEMBER_ROWS;
const MAX_SOURCES = 16;
const MAX_GIT_OUTPUT = 5 * 1024 * 1024;
const MAX_GIT_SCOPES = 64;
const FIRST_PARENT_WINDOW = 4096;
const EXTENDED_FIRST_PARENT_WINDOW = 16384;
const oid = value => typeof value === "string" && /^[a-f0-9]{40}$/.test(value);
const digest = value => typeof value === "string" && /^[a-f0-9]{64}$/.test(value);
const natural = value => Number.isSafeInteger(value) && value > 0;
const bytes = value => ArrayBuffer.isView(value) && value instanceof Uint8Array;
const typedArray = Object.getPrototypeOf(Uint8Array.prototype);
const lengthOf = Object.getOwnPropertyDescriptor(typedArray, "byteLength").get;
const offsetOf = Object.getOwnPropertyDescriptor(typedArray, "byteOffset").get;
const bufferOf = Object.getOwnPropertyDescriptor(typedArray, "buffer").get;
const sha256 = value => createHash("sha256").update(value).digest("hex");
const utf8 = new TextDecoder("utf-8", { fatal: true });
const outcomes = new Set(["accepted", "rejected", "fault"]);
const projections = new WeakMap();
const gitWitnesses = new WeakSet();
const retainedMembers = new WeakMap();
const memberIndexes = new Map();
let indexBytes = 0;
let indexRows = 0;

function seal(value, visit = () => {}) {
  if (value !== null && typeof value === "object") {
    for (const child of Object.values(value)) seal(child, visit);
    visit(value);
    Object.freeze(value);
  }
  return value;
}

function memberView(value, retain = false) {
  if (!bytes(value)) return null;
  const length = lengthOf.call(value);
  if (length > MAX_MEMBER) return null;
  const backing = bufferOf.call(value);
  const view = new Uint8Array(backing, offsetOf.call(value), length);
  // Only an ordinary buffer is safe to borrow for synchronous hash and parse.
  // No view into caller-owned bytes is put in the index.
  return retain || types.isSharedArrayBuffer(backing) ? Buffer.from(view) : view;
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

function localGit(repo, args, { allowAbsent = false, input } = {}) {
  try {
    return execFileSync("git", ["--no-replace-objects", "-C", repo, "-c", "protocol.allow=never", ...args], {
      env: {
        PATH: process.env.PATH || "/usr/bin:/bin", GIT_NO_LAZY_FETCH: "1", GIT_ALLOW_PROTOCOL: "",
        GIT_TERMINAL_PROMPT: "0", GIT_OPTIONAL_LOCKS: "0", GIT_CONFIG_NOSYSTEM: "1", GIT_CONFIG_GLOBAL: "/dev/null",
      },
      timeout: 5000, maxBuffer: MAX_GIT_OUTPUT, input, stdio: [input ? "pipe" : "ignore", "pipe", "ignore"],
    });
  } catch (error) {
    if (allowAbsent && error.status === 1) return null;
    throw new Error("Required local Git object or history unavailable", { cause: error });
  }
}

function gitBlobOid(repo, commit, path) {
  const entry = localGit(repo, ["ls-tree", "--full-tree", "-z", commit, "--", path]).toString("utf8");
  if (entry === "") return null;
  const match = /^100644 blob ([a-f0-9]{40})\t([^\0]+)\0$/.exec(entry);
  if (!match || match[2] !== path) throw new Error("Expected one regular Git tree entry");
  return match[1];
}

function verifyGitBlob(blobOid, content) {
  const actual = createHash("sha1").update(`blob ${content.length}\0`).update(content).digest("hex");
  if (actual !== blobOid) throw new Error("Retained blob bytes differ from Git object identity");
  return content;
}

function gitArtifact(path, blobOid, content) {
  const sha256OfBlob = sha256(content);
  return { path, blobOid, sha256: sha256OfBlob,
    identity: "git-artifact:" + sha256(JSON.stringify([REPO_ID, path, sha256OfBlob])) };
}

function gitBlob(repo, commit, path) {
  const blobOid = gitBlobOid(repo, commit, path);
  return blobOid ? gitArtifact(path, blobOid, verifyGitBlob(blobOid, localGit(repo, ["cat-file", "blob", blobOid]))) : null;
}

// Every input OID comes from a strict regular tree entry. Deduplicate only
// within this witness, and independently rehash every returned blob.
function gitArtifacts(repo, path, objectIds) {
  const singleReads = () => new Map(objectIds.map(id => [id, gitArtifact(path, id,
    verifyGitBlob(id, localGit(repo, ["cat-file", "blob", id])))]));
  if (objectIds.length < 2) return singleReads();
  let batch;
  try {
    batch = localGit(repo, ["cat-file", "--batch"], { input: Buffer.from(objectIds.join("\n") + "\n") });
  } catch (error) {
    // The existing per-object bound still applies if the combined reply is too large.
    if (error.cause?.code === "ENOBUFS") return singleReads();
    throw error;
  }
  let start = 0;
  const artifacts = new Map();
  for (const id of objectIds) {
    const headerEnd = batch.indexOf(10, start);
    const prefix = `${id} blob `;
    const header = headerEnd >= start ? batch.toString("ascii", start, headerEnd) : "";
    const size = header.startsWith(prefix) ? header.slice(prefix.length) : "";
    if (!/^(0|[1-9][0-9]{0,6})$/.test(size)) throw new Error("Required local Git object or history unavailable");
    const end = headerEnd + 1 + Number(size);
    if (batch[end] !== 10) throw new Error("Incomplete local Git blob batch");
    artifacts.set(id, gitArtifact(path, id, verifyGitBlob(id, batch.subarray(headerEnd + 1, end))));
    start = end + 1;
  }
  if (start !== batch.length) throw new Error("Unexpected local Git blob batch data");
  return artifacts;
}

// These joins run in deferred acquisition. Processing consumes the derived
// evidence without starting Git or looking up the current repository head.
export function readTransferArtifacts(repo, origin, use) {
  if (!gitWitnesses.has(origin) || !gitWitnesses.has(use) || !origin.landing || !use.landing
      || !origin.submitted || !use.submitted || origin.landing.landed === use.head) return null;
  const earlier = localGit(repo, ["merge-base", "--is-ancestor", origin.landing.landed, use.head], { allowAbsent: true });
  if (earlier === null || gitBlobOid(repo, use.head, origin.path) !== origin.submitted.blobOid) return null;
  return {
    sourceText: utf8.decode(localGit(repo, ["cat-file", "blob", origin.submitted.blobOid])),
    downstreamText: utf8.decode(localGit(repo, ["cat-file", "blob", use.submitted.blobOid])),
  };
}

function stableProofStatement(repo, witness, extendPublicationWindow = false) {
  if (!gitWitnesses.has(witness) || !witness.submitted || !witness.landing) return null;
  const scope = byPath(witness.path);
  const { landed, firstParent, historyRelation, published, mainAnchor } = witness.landing;
  if (scope.directory !== "proofs" || published?.blobOid !== witness.submitted.blobOid) return null;
  if (historyRelation !== "first_parent") {
    if (!extendPublicationWindow || historyRelation !== "ancestor") return null;
    // The wider scan is explicit deferred proof acquisition, never part of
    // ordinary repository normalization or the proof-length route.
    const retained = firstParentWindow(repo, mainAnchor, EXTENDED_FIRST_PARENT_WINDOW, firstParent);
    if (!retained.includes(landed)) return null;
  }
  const changedPaths = changes(repo, firstParent, landed);
  if (changedPaths.length !== 1 || changedPaths[0] !== witness.path) return null;
  const statementPath = "statements/" + scope.problem + ".lean";
  const oldStatement = gitBlob(repo, firstParent, statementPath);
  if (!oldStatement || gitBlobOid(repo, landed, statementPath) !== oldStatement.blobOid
      || gitBlobOid(repo, witness.head, statementPath) !== oldStatement.blobOid) return null;
  return oldStatement;
}

export function readComparableProofArtifacts(repo, witness) {
  if (!gitWitnesses.has(witness) || !witness.landing?.priorArtifact) return null;
  const statement = stableProofStatement(repo, witness);
  if (!statement) return null;
  const { published, priorArtifact } = witness.landing;
  return {
    statementDigest: statement.sha256,
    incumbent: utf8.decode(localGit(repo, ["cat-file", "blob", priorArtifact.blobOid])),
    candidate: utf8.decode(localGit(repo, ["cat-file", "blob", published.blobOid])),
  };
}

export function readDirectProofPublication(repo, witness, evidence) {
  const { artifact, publication, verification } = evidence;
  if (artifact?.path !== `proofs/${verification.problem}.lean`
      || artifact.identity !== witness?.submitted?.identity || publication.status !== "verified"
      || publication.landed !== witness.landing?.landed || evidence.pr.head !== witness.head
      || verification.status !== "accepted" || !["proof", "disproof"].includes(verification.polarity)
      || typeof verification.problem !== "string" || /\.R\d{1,2}\.H[1-4]$/.test(verification.problem)) return null;
  const declaration = "OMA.S_" + verification.problem.replace(/[^A-Za-z0-9]/g, "_") + ".main";
  if (verification.formalDeclaration !== declaration) return null;
  const statement = stableProofStatement(repo, witness, true);
  if (!statement) return null;
  // This is a comparable claim-version scope for the observed result. It
  // does not resolve mathematical priority, proof-method value or ownership.
  const claimScopeId = "claim-scope:" + sha256(JSON.stringify([
    "lts.direct-proof-claim.v1", REPO_ID, statement.path, statement.sha256, declaration,
  ]));
  return Object.freeze({ claimScopeId, statement, polarity: verification.polarity, declaration,
    publicationKind: publication.priorArtifact ? "replacement" : "added_proof_file" });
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

function firstParentWindow(repo, anchor, limit, excluded = null) {
  const args = ["rev-list", "--first-parent", `--max-count=${limit}`, anchor];
  if (excluded) args.push("^" + excluded);
  return localGit(repo, args).toString("ascii").trim().split("\n");
}

function gitEvidenceScope({ head, path, landing = null, mainAnchor = null, checkedMerges = [] }) {
  if (!oid(head) || !byPath(path) || (landing !== null && !oid(landing)) || (mainAnchor !== null && !oid(mainAnchor))
      || !Array.isArray(checkedMerges) || checkedMerges.length > MAX_SOURCES || !checkedMerges.every(oid)) {
    throw new TypeError("Invalid local Git evidence scope");
  }
  return { head, path, landing, mainAnchor, checkedMerges: [...checkedMerges] };
}

function sharedHistory(repo, anchor, landings) {
  const recent = firstParentWindow(repo, anchor, FIRST_PARENT_WINDOW);
  const recentSet = new Set(recent);
  const known = new Map([...landings].filter(landing => recentSet.has(landing)).map(landing => [landing, "first_parent"]));
  const older = [...landings].filter(landing => !known.has(landing));
  if (older.length > 1 && recent.length === FIRST_PARENT_WINDOW) {
    // Deeper first-parent hits establish generic ancestry only. They do
    // not widen the publication condition or replace checks for other branches.
    try {
      const extended = new Set(firstParentWindow(repo, recent.at(-1), EXTENDED_FIRST_PARENT_WINDOW - FIRST_PARENT_WINDOW + 1));
      for (const landing of older) if (extended.has(landing)) known.set(landing, "ancestor");
    } catch (error) {
      // An incomplete deeper export still uses the original exact lookup.
      if (!error.cause) throw error;
    }
  }
  return known;
}

function readGitEvidence(repo, { head, path, landing, mainAnchor, checkedMerges }, history = null) {
  gitParents(repo, head);
  const submittedOid = gitBlobOid(repo, head, path);
  const objectIds = new Set([submittedOid]);
  const witness = { head, path, submitted: null, landing: null, checkedMerges: [] };
  let priorOid, publishedOid;
  if (landing) {
    const parents = gitParents(repo, landing);
    const firstParent = parents[0] ?? null;
    priorOid = firstParent && gitBlobOid(repo, firstParent, path);
    publishedOid = gitBlobOid(repo, landing, path);
    objectIds.add(priorOid).add(publishedOid);
    let historyRelation = null;
    if (mainAnchor) {
      if (history?.has(landing)) historyRelation = history.get(landing);
      else {
        const recent = !history && firstParentWindow(repo, mainAnchor, FIRST_PARENT_WINDOW);
        if (recent && recent.includes(landing)) historyRelation = "first_parent";
        else if (localGit(repo, ["merge-base", "--is-ancestor", landing, mainAnchor], { allowAbsent: true }) !== null) {
          historyRelation = "ancestor";
        }
        history?.set(landing, historyRelation);
      }
    }
    witness.landing = { landed: landing, firstParent, parentHead: parents[1] ?? null, priorArtifact: null, published: null, mainAnchor,
      historyRelation, changesPath: firstParent !== null && changes(repo, firstParent, landing).includes(path) };
  }
  for (const merge of new Set(checkedMerges)) {
    const [base, submittedParent, extra] = gitParents(repo, merge);
    if (!base || submittedParent !== head || extra) continue;
    const paths = changes(repo, base, merge);
    const checkedOid = gitBlobOid(repo, merge, path);
    objectIds.add(checkedOid);
    if (paths.length === 1 && paths[0] === path && checkedOid && checkedOid === submittedOid) {
      witness.checkedMerges.push(merge);
    }
  }
  objectIds.delete(null);
  const artifacts = gitArtifacts(repo, path, [...objectIds]);
  witness.submitted = artifacts.get(submittedOid) ?? null;
  if (witness.landing) {
    witness.landing.priorArtifact = artifacts.get(priorOid) ?? null;
    witness.landing.published = artifacts.get(publishedOid) ?? null;
  }
  gitWitnesses.add(witness);
  return seal(witness);
}

// The acquisition helpers use immutable local objects. The adapter performs no I/O.
export function readLocalGitEvidence(repo, scope) {
  return readGitEvidence(repo, gitEvidenceScope(scope));
}

export function readLocalGitEvidenceBatch(repo, requests) {
  if (!Array.isArray(requests) || requests.length > MAX_GIT_SCOPES) throw new RangeError("Invalid local Git evidence batch size");
  const grouped = new Map();
  for (const [index, request] of requests.entries()) {
    const scope = gitEvidenceScope(request);
    const anchor = scope.landing ? scope.mainAnchor : null;
    const group = grouped.get(anchor) ?? [];
    group.push({ index, scope });
    grouped.set(anchor, group);
  }
  const witnesses = new Array(requests.length);
  for (const [anchor, group] of grouped) {
    // The ancestry evidence has one anchor and one checkout for this call.
    // No directory or anchor state is retained between acquisitions.
    const history = anchor && group.length > 1
      ? sharedHistory(repo, anchor, new Set(group.map(({ scope }) => scope.landing))) : null;
    for (const { index, scope } of group) witnesses[index] = readGitEvidence(repo, scope, history);
  }
  return witnesses;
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

// Optional owned handoff for a caller reusing the same retained member. The
// opaque token proves bytes through a private snapshot, not source authority.
export function retainBatchMember(member) {
  const snapshot = memberView(member, true);
  if (!snapshot) throw new RangeError("Invalid retained batch member bytes or size");
  const handle = Object.freeze({});
  retainedMembers.set(handle, { snapshot, checksum: sha256(snapshot) });
  return handle;
}

function parseMemberIndex(snapshot, onlyPr) {
  const byPr = new Map();
  let count = 0;
  try {
    for (const line of utf8.decode(snapshot).split("\n")) {
      if (!line.trim()) continue;
      const row = JSON.parse(line);
      if (++count > MAX_MEMBER_ROWS || row === null || typeof row !== "object" || Array.isArray(row)) return null;
      if (onlyPr === null ? !natural(row.pr) : row.pr !== onlyPr) continue;
      let candidates = byPr.get(row.pr);
      if (!candidates) byPr.set(row.pr, candidates = []);
      // Only fields used by the adapter are retained. The position counts
      // every nonblank record, including those not indexed by PR.
      candidates.push({ index: count, head: typeof row.head === "string" ? row.head : null,
        problem: typeof row.problem === "string" ? row.problem : null, merge: typeof row.merge === "string" ? row.merge : null,
        verdict: outcomes.has(row.verdict) ? row.verdict : null, polarity: ["proof", "disproof"].includes(row.polarity) ? row.polarity : null,
        t: natural(row.t) ? row.t : null, rechecked: typeof row.rechecked === "boolean" ? row.rechecked : row.rechecked === undefined ? undefined : null });
    }
  } catch {
    return null;
  }
  return { byPr, count };
}

function memberIndex(snapshot, checksum, prNumber, retained) {
  const cached = memberIndexes.get(checksum);
  if (cached) memberIndexes.delete(checksum);
  if (cached?.index !== undefined) {
    memberIndexes.set(checksum, cached);
    return cached.index;
  }
  // A raw member's first use stores only a small fingerprint. This avoids
  // building an all-PR index for a stream of unique cumulative members.
  const shared = retained || Boolean(cached);
  const index = parseMemberIndex(snapshot, shared ? null : prNumber);
  const size = shared ? snapshot.byteLength : 0, rows = shared ? (index?.count ?? 0) : 0;
  while (memberIndexes.size >= MAX_SOURCES || indexBytes + size > MAX_INDEXED_MEMBER_BYTES
         || indexRows + rows > MAX_INDEXED_MEMBER_ROWS) {
    const [oldest, evicted] = memberIndexes.entries().next().value;
    memberIndexes.delete(oldest);
    indexBytes -= evicted.size;
    indexRows -= evicted.rows;
  }
  memberIndexes.set(checksum, { index: shared ? index : undefined, size, rows });
  indexBytes += size;
  indexRows += rows;
  return index;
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
      || manifest.records > MAX_MEMBER_ROWS) {
    gaps.add("batch_manifest_not_pinned_or_bound");
    return [];
  }
  const retained = retainedMembers.get(member);
  if (!retained && !bytes(member)) {
    gaps.add("batch_member_bytes_missing");
    return [];
  }
  const snapshot = retained?.snapshot ?? memberView(member);
  const checksum = retained?.checksum ?? (snapshot && sha256(snapshot));
  if (!snapshot || checksum !== manifest.member_sha256) {
    gaps.add("batch_member_integrity_unresolved");
    return [];
  }
  const index = memberIndex(snapshot, checksum, pr.number, Boolean(retained));
  if (!index || index.count !== manifest.records) {
    gaps.add("batch_member_invalid");
    return [];
  }
  const matches = [];
  for (const row of index.byPr.get(pr.number) ?? []) {
    if (row.head !== pr.head_sha || row.problem !== problem || !outcomes.has(row.verdict)
        || !git.checkedMerges.includes(row.merge) || !natural(row.t) || row.t > 253402300799
        || (row.rechecked !== undefined && typeof row.rechecked !== "boolean")) {
      gaps.add("batch_verdict_scope_or_checked_merge_unresolved");
      continue;
    }
    matches.push({
      status: row.verdict, polarity: row.polarity,
      formalDeclaration: null,
      provenance: { lane: "batch", runId: source.source_run, artifactId: artifact.id, row: row.index,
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
  const fields = ["repository", "pullRequest", "git", "ordinary", "batch", "headCommit"];
  if (!packet || typeof packet !== "object" || Array.isArray(packet) || Object.keys(packet).some(key => !fields.includes(key))) {
    throw new TypeError("Unexpected repository evidence input");
  }
  const { repository, pullRequest, git, ordinary = [], batch = [], headCommit } = packet;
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
  const publication = publicationFor(pr, boundGit, gaps);
  const verification = verificationFor(records, scope, gaps);
  return seal({
    version: "lts.repository-evidence.v1",
    repository: { provider: "github", id: REPO_ID, name: REPO },
    pr: { number, head: pr.head_sha, state: pr.state, merged: pr.merged },
    roles: { submitter, commitAuthor, commitSignature },
    artifact, publication, verification,
    provenance: { repositoryDigest: projections.get(repository), pullRequestDigest: projections.get(pullRequest),
      commitDigest: commit?.sha === pr.head_sha ? projections.get(headCommit) : null },
    gaps: [...gaps].sort(),
  });
}
