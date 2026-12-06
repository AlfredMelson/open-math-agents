import { randomUUID, sign, verify } from "node:crypto";
import { DatabaseSync } from "node:sqlite";
import { sha256 } from "../automated/evaluate.mjs";
import { canonical, capturedPageDigest, capturedRecord, decideRecord, digestValue, identifier, positive, shape } from "./evidence.mjs";

const pageLimit = 256;
const permitLimitMs = 12_000;
const permitFields = ["session", "scopeDigest", "stream", "generation", "lane", "first", "count", "reservation",
  "issuedAtMs", "expiresAtMs"];
const frontierFields = ["stream", "generation", "lane", "first", "last", "pages"];
const held = state => ({ state, captured: 0, decisions: [] });
const lanes = new Set(["prospective", "historical"]);
const key = (stream, generation) => JSON.stringify([stream, generation]);

const schema = `
  PRAGMA journal_mode = WAL;
  PRAGMA synchronous = FULL;
  PRAGMA foreign_keys = ON;
  PRAGMA busy_timeout = 0;
  CREATE TABLE IF NOT EXISTS processing_scope (
    stream TEXT, generation TEXT, manifest_digest TEXT NOT NULL, next_position INTEGER NOT NULL,
    complete INTEGER NOT NULL CHECK (complete IN (0,1)), PRIMARY KEY(stream,generation)
  ) WITHOUT ROWID;
  CREATE TABLE IF NOT EXISTS processing_artifact (
    locator TEXT, revision TEXT, digest TEXT NOT NULL, PRIMARY KEY(locator,revision)
  ) WITHOUT ROWID;
  CREATE TABLE IF NOT EXISTS processing_work (
    work_id TEXT, purpose_id TEXT, target_id TEXT NOT NULL, alias TEXT NOT NULL, source_digest TEXT, result_digest TEXT,
    rank INTEGER NOT NULL, PRIMARY KEY(work_id,purpose_id), UNIQUE(alias,purpose_id)
  ) WITHOUT ROWID;
  CREATE INDEX IF NOT EXISTS processing_work_by_target ON processing_work(target_id,purpose_id,rank);
  CREATE TABLE IF NOT EXISTS processing_observation (
    stream TEXT, generation TEXT, position INTEGER, locator TEXT NOT NULL, revision TEXT NOT NULL,
    digest TEXT NOT NULL, decision TEXT NOT NULL, PRIMARY KEY(stream,generation,position),
    FOREIGN KEY(stream,generation) REFERENCES processing_scope(stream,generation)
  ) WITHOUT ROWID;
`;

function approvedManifest(manifest) {
  if (!shape(manifest, frontierFields)) throw new TypeError("invalid source frontier");
  const { stream, generation, lane, first, last, pages } = manifest;
  if (!identifier(stream) || !identifier(generation) || !lanes.has(lane) || !positive(first)
      || !positive(last) || last < first || last === Number.MAX_SAFE_INTEGER
      || !Array.isArray(pages) || !pages.length || pages.length > 4096) throw new TypeError("invalid source frontier");
  let next = first;
  const plan = new Map();
  for (const page of pages) {
    if (!Array.isArray(page) || page.length !== 3) throw new TypeError("invalid custody page");
    const [start, count, digest] = page;
    if (start !== next || !positive(count) || count > pageLimit || !digestValue(digest)
        || start + count > last + 1) throw new TypeError("incomplete or overlapping source membership");
    plan.set(start, { count, digest });
    next += count;
  }
  if (next !== last + 1) throw new TypeError("incomplete source membership");
  const scopeDigest = sha256(canonical(["lts.processing-frontier.v1", stream, generation, lane, first, last, pages], 524_288));
  return { stream, generation, lane, first, last, plan, scopeDigest };
}

export function processingPageDigest(records) {
  if (!Array.isArray(records) || !records.length || records.length > pageLimit) throw new RangeError("invalid custody page size");
  return capturedPageDigest(records.map(capturedRecord));
}

function permitBytes(issuer, body) {
  if (!identifier(issuer) || !shape(body, permitFields)) throw new TypeError("invalid capacity permit");
  return Buffer.from(canonical(["lts.processing-capacity.v1", issuer, body], 4096));
}

export function signProcessingPermit(issuer, body, privateKey) {
  return { issuer, body, signature: sign(null, permitBytes(issuer, body), privateKey).toString("base64") };
}

const rank = result => result.reasons.includes("equivalent_prior_recognition") || result.status === "duplicate" ? 3
  : result.status === "hypothetical" && result.valuation ? 2 : result.valuation ? 1 : 0;
const nonAward = (result, status, reason) => ({ policyId: result.policyId ?? null, policyRevision: result.policyRevision ?? null,
  policyDigest: result.policyDigest ?? null, category: result.category ?? null, status, reasons: [reason],
  valuation: null, resultDigest: null, earned: false, issuanceEnabled: false });

export class RecognitionProcessor {
  #path;
  #db;
  #queries;
  #manifests = new Map();
  #capacity;
  #evaluationTrust;
  #historical;
  #activeRead;
  #session = randomUUID();

  constructor(path, { manifests = [], evaluationTrust = new Map(), capacity = null, historical = null } = {}) {
    if (!Array.isArray(manifests) || manifests.length > 64) throw new TypeError("invalid source manifest list");
    this.#path = path;
    this.#evaluationTrust = new Map([...evaluationTrust].map(([issuer, entry]) => [issuer, Object.freeze({ ...entry })]));
    if (capacity && (!identifier(capacity.issuer) || capacity.publicKey?.asymmetricKeyType !== "ed25519"
        || capacity.publicKey.type !== "public" || typeof capacity.observe !== "function"
        || [...this.#evaluationTrust.values()].some(entry => entry.publicKey?.asymmetricKeyType === "ed25519"
          && entry.publicKey.equals(capacity.publicKey)))) throw new TypeError("capacity authority must be independent");
    this.#capacity = capacity ? { ...capacity } : null;
    this.#historical = historical?.enableFixtures === true && typeof historical.isPaused === "function"
      ? { isPaused: historical.isPaused } : null;
    for (const raw of manifests) {
      const manifest = approvedManifest(raw);
      const scopeKey = key(manifest.stream, manifest.generation);
      if (this.#manifests.has(scopeKey)) throw new TypeError("conflicting source generation");
      this.#manifests.set(scopeKey, manifest);
    }
  }

  permitBinding(request, { reservation, expiresAtMs }) {
    const { stream, generation, first } = request;
    const manifest = this.#manifests.get(key(stream, generation));
    const page = manifest?.plan.get(first);
    if (!page || !identifier(reservation)) throw new TypeError("no approved source page for permit");
    return { session: this.#session, scopeDigest: manifest.scopeDigest, stream, generation, lane: manifest.lane,
      first, count: page.count, reservation, issuedAtMs: Date.now(), expiresAtMs };
  }

  #validPermit(permit, request, manifest, page) {
    const authority = this.#capacity;
    if (!authority || !shape(permit, ["issuer", "body", "signature"]) || permit.issuer !== authority.issuer
        || typeof permit.signature !== "string" || !/^[A-Za-z0-9+/]{86}==$/.test(permit.signature)
        || !shape(permit.body, permitFields)) return false;
    const body = permit.body;
    const now = Date.now();
    if (body.session !== this.#session || body.scopeDigest !== manifest.scopeDigest
        || body.lane !== manifest.lane || body.stream !== manifest.stream || body.generation !== manifest.generation
        || body.first !== request.first || body.count !== page.count || !identifier(body.reservation)
        || !positive(body.issuedAtMs) || !positive(body.expiresAtMs) || body.issuedAtMs > now
        || body.expiresAtMs <= now || body.expiresAtMs - body.issuedAtMs > permitLimitMs) return false;
    return verify(null, permitBytes(permit.issuer, body), authority.publicKey, Buffer.from(permit.signature, "base64"));
  }

  #historicalPaused() {
    try { return !this.#historical || this.#historical.isPaused() !== false; }
    catch { return true; }
  }

  #canRun(permit, phase) {
    const now = Date.now();
    if (now < permit.body.issuedAtMs || now >= permit.body.expiresAtMs
        || (permit.body.lane === "historical" && this.#historicalPaused())) return false;
    try { return this.#capacity.observe(Object.freeze({ ...permit.body, phase })) === true; }
    catch { return false; }
  }

  #open() {
    if (this.#db) return;
    const db = new DatabaseSync(this.#path);
    try {
      db.exec(schema);
      this.#queries = {
        scope: db.prepare("SELECT manifest_digest, next_position, complete FROM processing_scope WHERE stream=? AND generation=?"),
        beginScope: db.prepare("INSERT INTO processing_scope VALUES (?,?,?,?,0) ON CONFLICT DO NOTHING"),
        updateScope: db.prepare("UPDATE processing_scope SET next_position=?, complete=? WHERE stream=? AND generation=?"),
        artifact: db.prepare("SELECT digest FROM processing_artifact WHERE locator=? AND revision=?"),
        saveArtifact: db.prepare("INSERT INTO processing_artifact VALUES (?,?,?)"),
        work: db.prepare("SELECT alias, source_digest, result_digest, rank FROM processing_work WHERE work_id=? AND purpose_id=?"),
        workByAlias: db.prepare("SELECT work_id FROM processing_work WHERE alias=? AND purpose_id=?"),
        valuedTarget: db.prepare("SELECT work_id FROM processing_work WHERE target_id=? AND purpose_id=? AND rank>0 AND work_id<>? LIMIT 1"),
        saveWork: db.prepare("INSERT INTO processing_work VALUES (?,?,?,?,?,?,?)"),
        updateWork: db.prepare("UPDATE processing_work SET source_digest=?, result_digest=?, rank=? WHERE work_id=? AND purpose_id=?"),
        saveObservation: db.prepare("INSERT INTO processing_observation VALUES (?,?,?,?,?,?,?)"),
        replay: db.prepare("SELECT locator, revision, digest, decision FROM processing_observation "
          + "WHERE stream=? AND generation=? AND position>=? AND position<? ORDER BY position"),
      };
      this.#db = db;
    } catch (error) {
      db.close();
      throw error;
    }
  }

  #prospectivePending() {
    return [...this.#manifests.values()].some(manifest => manifest.lane === "prospective"
      && this.#queries.scope.get(manifest.stream, manifest.generation)?.complete !== 1);
  }

  #capture(row, lane) {
    const q = this.#queries;
    const artifact = q.artifact.get(row.locator, row.revision);
    if (artifact && artifact.digest !== row.contentDigest) {
      return nonAward({ reasons: [] }, "held", "immutable_source_revision_conflict");
    }
    if (!artifact) q.saveArtifact.run(row.locator, row.revision, row.contentDigest);
    const { work, result } = decideRecord(row, lane, this.#evaluationTrust);
    if (!work) return artifact ? nonAward(result, "duplicate", "same_immutable_source_revision") : result;
    const identity = { workId: work.workId, purposeId: work.purposeId, targetId: work.targetId };
    const finish = value => ({ ...value, ...identity });
    const exact = q.work.get(work.workId, work.purposeId);
    const alias = q.workByAlias.get(work.alias, work.purposeId);
    if ((exact && exact.alias !== work.alias) || (alias && alias.work_id !== work.workId)) {
      return finish(nonAward(result, "held", "conflicting_canonical_work_or_artifact_purpose"));
    }
    const incomingRank = rank(result);
    const sourceDigest = result.sourceDigest ?? null;
    const resultDigest = result.resultDigest ?? null;
    if (result.valuation && q.valuedTarget.get(work.targetId, work.purposeId, work.workId)) {
      return finish(nonAward(result, "held", "target_purpose_overlap_unresolved"));
    }
    if (!exact) {
      q.saveWork.run(work.workId, work.purposeId, work.targetId, work.alias, sourceDigest, resultDigest, incomingRank);
    } else {
      if ((exact.rank > 0 && exact.source_digest && sourceDigest && exact.source_digest !== sourceDigest)
          || (exact.result_digest && resultDigest && exact.result_digest !== resultDigest)) {
        return finish(nonAward(result, "held", "conflicting_evidence_for_canonical_purpose"));
      }
      if (incomingRank <= exact.rank) return finish(nonAward(result, "duplicate", "same_canonical_work_purpose"));
      q.updateWork.run(sourceDigest ?? exact.source_digest, resultDigest ?? exact.result_digest, incomingRank,
        work.workId, work.purposeId);
    }
    return finish(incomingRank === 3 ? nonAward(result, "duplicate", "equivalent_prior_recognition") : result);
  }

  #admit(request, fields) {
    if (!shape(request, fields)
        || !identifier(request.stream) || !identifier(request.generation) || !positive(request.first)) return held("invalid-request");
    const { stream, generation, first } = request;
    const proposed = request.permit;
    const permit = shape(proposed, ["issuer", "body", "signature"]) && shape(proposed.body, permitFields)
      ? { issuer: proposed.issuer, body: { ...proposed.body }, signature: proposed.signature } : null;
    const manifest = this.#manifests.get(key(stream, generation));
    const page = manifest?.plan.get(first);
    if (!page) return held("out-of-scope");
    if (manifest.lane === "historical" && (!stream.startsWith("fixture:") || !generation.startsWith("fixture:")
        || this.#historicalPaused())) return held("historical-closed");
    if (!this.#validPermit(permit, request, manifest, page) || !this.#canRun(permit, "before-read")) return held("capacity-held");
    return { manifest, page, permit };
  }

  async processDeferredPage(request, loadRecords, signal) {
    if (typeof loadRecords !== "function") return held("invalid-request");
    if (this.#activeRead) return held("reader-busy");
    const admission = this.#admit(request, ["stream", "generation", "first", "permit"]);
    if (!admission.page) return admission;
    const { permit } = admission;
    const timeLeft = permit.body.expiresAtMs - Date.now();
    if (timeLeft <= 0 || signal?.aborted) return held("capacity-held");
    const activeRead = new AbortController();
    const readSignal = AbortSignal.any([activeRead.signal, AbortSignal.timeout(timeLeft), ...(signal ? [signal] : [])]);
    this.#activeRead = activeRead;
    let records;
    try {
      records = await loadRecords(Object.freeze({ stream: permit.body.stream, generation: permit.body.generation,
        first: permit.body.first, count: admission.page.count, signal: readSignal }));
    } catch (error) {
      if (readSignal.aborted) return held("capacity-held");
      throw error;
    } finally {
      this.#activeRead = undefined;
    }
    if (readSignal.aborted) return held("capacity-held");
    // Recheck authority after asynchronous I/O, before canonicalization or any write.
    return this.processBatch({ stream: permit.body.stream, generation: permit.body.generation,
      first: permit.body.first, permit, records });
  }

  processBatch(request) {
    if (this.#activeRead) return held("reader-busy");
    const admission = this.#admit(request, ["stream", "generation", "first", "records", "permit"]);
    if (!admission.page) return admission;
    const { manifest, page, permit } = admission;
    const { stream, generation, first, records } = request;
    let rows;
    try {
      if (!Array.isArray(records) || records.length !== page.count) return held("membership-conflict");
      rows = [];
      for (const record of records) {
        if (!this.#canRun(permit, "before-capture")) return held("capacity-held");
        rows.push(capturedRecord(record));
      }
      if (manifest.lane === "historical" && rows.some(row => !row.locator.startsWith("fixture:"))) return held("historical-closed");
      if (capturedPageDigest(rows) !== page.digest) return held("membership-conflict");
    } catch {
      return held("membership-conflict");
    }
    if (!this.#canRun(permit, "before-transaction")) return held("capacity-held");

    let inTransaction = false;
    const rollback = state => {
      this.#db.exec("ROLLBACK");
      inTransaction = false;
      return held(state);
    };
    try {
      this.#open();
      this.#db.exec("BEGIN IMMEDIATE");
      inTransaction = true;
      if (manifest.lane === "historical" && this.#prospectivePending()) return rollback("prospective-priority");
      const q = this.#queries;
      q.beginScope.run(stream, generation, manifest.scopeDigest, manifest.first);
      const scope = q.scope.get(stream, generation);
      if (scope.manifest_digest !== manifest.scopeDigest) return rollback("manifest-conflict");
      const end = first + rows.length;
      if (scope.next_position > first) {
        const replay = q.replay.all(stream, generation, first, end);
        if (replay.length !== rows.length || replay.some((receipt, index) => receipt.locator !== rows[index].locator
            || receipt.revision !== rows[index].revision || receipt.digest !== rows[index].contentDigest)) return rollback("checkpoint-conflict");
        this.#db.exec("ROLLBACK");
        inTransaction = false;
        return { state: "replay", captured: 0, next: scope.next_position, decisions: replay.map(row => JSON.parse(row.decision)) };
      }
      if (scope.next_position !== first) return rollback("checkpoint-gap");
      const decisions = [];
      for (const [offset, row] of rows.entries()) {
        if (!this.#canRun(permit, "before-row")) return rollback("capacity-held");
        const decision = this.#capture(row, manifest.lane);
        q.saveObservation.run(stream, generation, first + offset, row.locator, row.revision, row.contentDigest, JSON.stringify(decision));
        decisions.push(decision);
      }
      const complete = end === manifest.last + 1;
      q.updateScope.run(end, Number(complete), stream, generation);
      if (!this.#canRun(permit, "before-commit")) return rollback("capacity-held");
      this.#db.exec("COMMIT");
      inTransaction = false;
      return { state: complete ? "complete" : "captured", captured: decisions.length, next: end, decisions };
    } catch (error) {
      if (inTransaction) this.#db.exec("ROLLBACK");
      if (typeof error.errcode === "number" && [5, 6].includes(error.errcode & 255)) return held("sink-busy");
      throw error;
    }
  }

  close() {
    this.#activeRead?.abort();
    if (!this.#db) return;
    this.#db.close();
    this.#db = undefined;
    this.#queries = undefined;
  }
}

// An out-of-band runner supplies pages and independent permits. Failure parks
// the async consumer so an upstream producer never waits for a retry.
export async function* processDeferredBatches(processor, batches) {
  for await (const batch of batches) {
    const outcome = processor.processBatch(batch);
    yield outcome;
    if (!["complete", "captured", "replay"].includes(outcome.state)) return;
  }
}
