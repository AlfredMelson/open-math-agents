import { randomUUID, sign, verify } from "node:crypto";
import { DatabaseSync } from "node:sqlite";
import { policyBinding, sha256 } from "../automated/evaluate.mjs";
import { transferPolicy } from "../implementation/transfer.mjs";
import { assessRecord, canonical, captureDisposition, capturedPageDigest, capturedRecord,
  digestValue, identifier, positive, shape } from "./evidence.mjs";
import { authorizedReview, cutFactLimit, evaluateCut, validTarget } from "./cut.mjs";
import { evaluateSemanticCut } from "./semantic-effects.mjs";
import { mathematicalPurpose, reviewMathematicalCut } from "./mathematical-effects.mjs";
export { signEffectMapping, signReviewPermit } from "./cut.mjs";
export { signE02ReleaseFrontier } from "./semantic-effects.mjs";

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
    stream TEXT, generation TEXT, lane TEXT NOT NULL, manifest_digest TEXT NOT NULL, next_position INTEGER NOT NULL,
    complete INTEGER NOT NULL CHECK (complete IN (0,1)), PRIMARY KEY(stream,generation)
  ) WITHOUT ROWID;
  CREATE TABLE IF NOT EXISTS processing_fact (
    digest TEXT PRIMARY KEY, kind TEXT NOT NULL, evidence TEXT NOT NULL,
    target_id TEXT, purpose_id TEXT, work_id TEXT, comparison TEXT, transition TEXT,
    assessment TEXT NOT NULL, evaluation_context TEXT NOT NULL, dependencies TEXT NOT NULL, lane TEXT NOT NULL
  );
  CREATE INDEX IF NOT EXISTS processing_fact_by_target ON processing_fact(target_id,purpose_id);
  CREATE INDEX IF NOT EXISTS processing_fact_by_work ON processing_fact(work_id,purpose_id,target_id);
  CREATE INDEX IF NOT EXISTS processing_fact_by_comparison ON processing_fact(comparison) WHERE comparison IS NOT NULL;
  CREATE INDEX IF NOT EXISTS processing_fact_by_transition ON processing_fact(transition) WHERE transition IS NOT NULL;
  CREATE TABLE IF NOT EXISTS processing_observation (
    stream TEXT, generation TEXT, position INTEGER, locator TEXT NOT NULL, revision TEXT NOT NULL,
    digest TEXT NOT NULL, decision TEXT NOT NULL, PRIMARY KEY(stream,generation,position),
    FOREIGN KEY(stream,generation) REFERENCES processing_scope(stream,generation),
    FOREIGN KEY(digest) REFERENCES processing_fact(digest)
  ) WITHOUT ROWID;
  CREATE TABLE IF NOT EXISTS processing_source (
    locator TEXT, revision TEXT, digest TEXT, PRIMARY KEY(locator,revision,digest)
  ) WITHOUT ROWID;
  CREATE INDEX IF NOT EXISTS processing_source_by_digest ON processing_source(digest);
  CREATE TABLE IF NOT EXISTS processing_prospective (
    digest TEXT PRIMARY KEY
  ) WITHOUT ROWID;
  PRAGMA user_version = 5;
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

const preparedPages = new WeakMap();

export function prepareProcessingPage(records) {
  if (!Array.isArray(records) || !records.length || records.length > pageLimit) throw new RangeError("invalid custody page size");
  const rows = records.map(capturedRecord);
  const handle = Object.freeze({ digest: capturedPageDigest(rows) });
  preparedPages.set(handle, rows);
  return handle;
}

export function processingPageDigest(records) {
  return prepareProcessingPage(records).digest;
}

function permitBytes(issuer, body) {
  if (!identifier(issuer) || !shape(body, permitFields)) throw new TypeError("invalid capacity permit");
  return Buffer.from(canonical(["lts.processing-capacity.v1", issuer, body], 4096));
}

export function signProcessingPermit(issuer, body, privateKey) {
  return { issuer, body, signature: sign(null, permitBytes(issuer, body), privateKey).toString("base64") };
}

export class RecognitionProcessor {
  #path;
  #db;
  #queries;
  #manifests = new Map();
  #capacity;
  #effectAuthority;
  #mathematical;
  #mathematicalContext;
  #evaluationTrust;
  #grantIdentities = new Map();
  #keyRoles = new Map();
  #dependencyContexts = new Map();
  #reviewMemo = new Map();
  #cutDigest;
  #historical;
  #activeRead;
  #session = randomUUID();

  constructor(path, { manifests = [], evaluationTrust = new Map(), capacity = null, historical = null,
    effectAuthority = null, mathematical = null } = {}) {
    if (!Array.isArray(manifests) || manifests.length > 64) throw new TypeError("invalid source manifest list");
    this.#path = path;
    this.#evaluationTrust = new Map([...evaluationTrust].map(([issuer, entry]) => [issuer, Object.freeze({ ...entry })]));
    for (const [issuer, entry] of this.#evaluationTrust) {
      if (!identifier(issuer) || !identifier(entry.kind) || entry.publicKey?.type !== "public"
          || entry.publicKey.asymmetricKeyType !== "ed25519") throw new TypeError("invalid evidence authority");
      const fingerprint = sha256(entry.publicKey.export({ type: "spki", format: "der" }));
      this.#grantIdentities.set(issuer, [entry.kind, fingerprint]);
      const roles = this.#keyRoles.get(fingerprint) ?? new Set();
      roles.add(entry.kind);
      this.#keyRoles.set(fingerprint, roles);
    }
    if (mathematical) {
      const { asOf, schedule, scheduleDigest, policies } = mathematical;
      if (!positive(asOf) || !digestValue(scheduleDigest) || !(policies instanceof Map) || policies.size > 16) {
        throw new TypeError("invalid mathematical policy configuration");
      }
      const sealed = new Map();
      for (const [digest, entry] of policies) {
        if (!digestValue(digest) || !Buffer.isBuffer(entry?.contractBytes) || entry.contractBytes.length > 8192
            || !Buffer.isBuffer(entry.comparisonRegistryBytes) || entry.comparisonRegistryBytes.length > 262_144) {
          throw new TypeError("invalid mathematical policy bytes");
        }
        sealed.set(digest, { contractBytes: Buffer.from(entry.contractBytes),
          comparisonRegistryBytes: Buffer.from(entry.comparisonRegistryBytes),
          calibrationApproval: structuredClone(entry.calibrationApproval ?? null) });
      }
      if (new Set([...sealed.values()].map(entry => sha256(entry.comparisonRegistryBytes))).size > 1) {
        throw new TypeError("mathematical policy revisions require one independently sealed comparison registry");
      }
      const grants = [...this.#evaluationTrust.keys()].sort().map(issuer => {
        const { validFrom, validThrough, revokedAt } = this.#evaluationTrust.get(issuer);
        return [issuer, ...this.#grantIdentities.get(issuer), validFrom ?? null, validThrough ?? null, revokedAt ?? null];
      });
      this.#mathematical = { asOf, schedule: structuredClone(schedule), scheduleDigest, policies: sealed };
      this.#mathematicalContext = sha256(JSON.stringify(["mathematical-context.v2", asOf, scheduleDigest, schedule, grants,
        [...sealed.keys()].sort().map(digest => {
          const { contractBytes, comparisonRegistryBytes, calibrationApproval } = sealed.get(digest);
          return [digest, sha256(contractBytes), sha256(comparisonRegistryBytes), calibrationApproval];
        })]));
    }
    if (capacity && (!identifier(capacity.issuer) || capacity.publicKey?.asymmetricKeyType !== "ed25519"
        || capacity.publicKey.type !== "public" || typeof capacity.observe !== "function"
        || [...this.#evaluationTrust.values()].some(entry => entry.publicKey?.asymmetricKeyType === "ed25519"
          && entry.publicKey.equals(capacity.publicKey)))) throw new TypeError("capacity authority must be independent");
    this.#capacity = capacity ? { ...capacity } : null;
    if (effectAuthority && (!identifier(effectAuthority.issuer) || effectAuthority.publicKey?.type !== "public"
        || effectAuthority.publicKey.asymmetricKeyType !== "ed25519" || capacity?.issuer === effectAuthority.issuer
        || capacity?.publicKey.equals(effectAuthority.publicKey) || this.#evaluationTrust.has(effectAuthority.issuer)
        || [...this.#evaluationTrust.values()].some(entry => entry.publicKey.equals(effectAuthority.publicKey)))) {
      throw new TypeError("effect authority must be independent");
    }
    this.#effectAuthority = effectAuthority ? { ...effectAuthority } : null;
    this.#historical = historical?.enableFixtures === true && typeof historical.isPaused === "function"
      ? { isPaused: historical.isPaused } : null;
    for (const raw of manifests) {
      const manifest = approvedManifest(raw);
      const scopeKey = key(manifest.stream, manifest.generation);
      if (this.#manifests.has(scopeKey)) throw new TypeError("conflicting source generation");
      this.#manifests.set(scopeKey, manifest);
    }
    this.#cutDigest = sha256(canonical(["lts.processing-complete-cut.v1",
      [...this.#manifests.values()].map(manifest => manifest.scopeDigest).sort()]));
  }

  reviewBinding({ targetId, purposeId }, { reservation, expiresAtMs }) {
    if (!validTarget(targetId) || !identifier(purposeId) || !identifier(reservation)) throw new TypeError("invalid cut address");
    return { session: this.#session, cutDigest: this.#cutDigest, targetId, purposeId, reservation,
      issuedAtMs: Date.now(), expiresAtMs };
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
      const { user_version: version } = db.prepare("PRAGMA user_version").get();
      if (version !== 5 && (version !== 0 ||
          db.prepare("SELECT 1 FROM sqlite_schema WHERE name='processing_scope'").get())) {
        throw new Error("Receipt schema changed. Rebuild a new store from the retained manifests and preserve the original store.");
      }
      if (version === 0) db.exec(schema);
      else db.exec("PRAGMA synchronous=FULL; PRAGMA foreign_keys=ON; PRAGMA busy_timeout=0");
      this.#queries = {
        scope: db.prepare("SELECT manifest_digest, next_position, complete FROM processing_scope WHERE stream=? AND generation=?"),
        beginScope: db.prepare("INSERT INTO processing_scope VALUES (?,?,?,?,?,0) ON CONFLICT DO NOTHING"),
        updateScope: db.prepare("UPDATE processing_scope SET next_position=?, complete=? WHERE stream=? AND generation=?"),
        cutMembership: db.prepare("SELECT stream,generation,manifest_digest,complete FROM processing_scope LIMIT 65"),
        cachedFact: db.prepare("SELECT assessment,evaluation_context,lane FROM processing_fact WHERE digest=?"),
        saveFact: db.prepare("INSERT INTO processing_fact VALUES (?,?,?,?,?,?,?,?,?,?,?,?)"),
        saveSource: db.prepare("INSERT OR IGNORE INTO processing_source VALUES (?,?,?)"),
        saveProspective: db.prepare("INSERT OR IGNORE INTO processing_prospective VALUES (?)"),
        factsForTarget: db.prepare(`
          SELECT f.digest,f.kind,f.assessment,f.evaluation_context,f.dependencies,f.lane,f.work_id,f.comparison,f.transition,
            f.lane='prospective' OR EXISTS (SELECT 1 FROM processing_prospective p WHERE p.digest=f.digest) AS prospective,
            EXISTS (SELECT 1 FROM processing_source a WHERE a.digest=f.digest AND (
              EXISTS (SELECT 1 FROM processing_source b WHERE (b.locator,b.revision)=(a.locator,a.revision) AND b.digest<a.digest)
              OR EXISTS (SELECT 1 FROM processing_source b WHERE (b.locator,b.revision)=(a.locator,a.revision) AND b.digest>a.digest)
            )) AS immutable_conflict
          FROM processing_fact f WHERE f.target_id=? AND f.purpose_id=? LIMIT ?
        `),
        relatedFacts: db.prepare(`
          SELECT f.digest,f.kind,f.assessment,f.evaluation_context,f.dependencies,f.lane,
            f.lane='prospective' OR EXISTS (SELECT 1 FROM processing_prospective p WHERE p.digest=f.digest) AS prospective
          FROM processing_fact f WHERE f.target_id<>?
            AND ((f.work_id,f.purpose_id)=(?,?) OR f.comparison=?) LIMIT ?
        `),
        transitionPeers: db.prepare(`
          SELECT f.digest,f.kind,f.assessment,f.evaluation_context,f.dependencies,f.lane,
            f.lane='prospective' OR EXISTS (SELECT 1 FROM processing_prospective p WHERE p.digest=f.digest) AS prospective
          FROM processing_fact f WHERE f.transition=? AND f.kind='automated' AND f.target_id<>? LIMIT ?
        `),
        achievementPeers: db.prepare(`
          SELECT f.digest,f.kind,f.assessment,f.evaluation_context,f.dependencies,f.lane,
            f.lane='prospective' OR EXISTS (SELECT 1 FROM processing_prospective p WHERE p.digest=f.digest) AS prospective
          FROM processing_fact f WHERE f.transition=? AND f.kind='mathematical' AND f.work_id<>? LIMIT ?
        `),
        factEvidence: db.prepare("SELECT evidence FROM processing_fact WHERE digest=?"),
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
    const dependencyKey = row.kind === "mathematical" ? '["mathematical-effect"]' : JSON.stringify(row.kind === "automated"
      ? ["source", "identity", "accounting"].map(role => {
        const issuer = row.evidence?.[role]?.issuer;
        return identifier(issuer) ? issuer : null;
      }) : []);
    const context = this.#context(dependencyKey);
    const cached = this.#queries.cachedFact.get(row.contentDigest);
    const assessed = cached?.lane === lane && cached.evaluation_context === context
      ? JSON.parse(cached.assessment) : assessRecord(row, lane, this.#evaluationTrust, this.#mathematical);
    if (!cached) {
      const { work, comparison, transition } = assessed;
      this.#queries.saveFact.run(row.contentDigest, row.kind, row.snapshot,
        work?.targetId ?? null, work?.purposeId ?? null, work?.workId ?? null, comparison, transition,
        JSON.stringify(assessed), context, dependencyKey, lane);
    }
    this.#queries.saveSource.run(row.locator, row.revision, row.contentDigest);
    if (cached?.lane === "historical" && lane === "prospective") this.#queries.saveProspective.run(row.contentDigest);
    return captureDisposition(assessed);
  }

  #context(key) {
    if (key === '["mathematical-effect"]') return this.#mathematicalContext ?? "no-authorized-mathematical-policy";
    const cached = this.#dependencyContexts.get(key);
    if (cached) return cached;
    const issuers = JSON.parse(key);
    const grants = issuers.map(issuer => this.#grantIdentities.get(issuer) ?? null);
    const accountingRoles = this.#keyRoles.get(grants[2]?.[1]);
    const sharedAccountingKey = ["source", "benchmark", "identity"].some(role => accountingRoles?.has(role));
    const context = sha256(canonical(["lts.processing-evaluation.v5", policyBinding.policyDigest,
      transferPolicy.policyDigest, issuers, grants, sharedAccountingKey]));
    if (this.#dependencyContexts.size >= 256) this.#dependencyContexts.delete(this.#dependencyContexts.keys().next().value);
    this.#dependencyContexts.set(key, context);
    return context;
  }

  #currentFact(row, diagnostics) {
    const lane = row.prospective ? "prospective" : "historical";
    if (row.lane === lane && row.evaluation_context === this.#context(row.dependencies)) {
      diagnostics.reused += 1;
      return JSON.parse(row.assessment);
    }
    const memoKey = lane + ":" + row.digest;
    if (this.#reviewMemo.has(memoKey)) {
      diagnostics.reused += 1;
      return this.#reviewMemo.get(memoKey);
    }
    const assessed = assessRecord({ kind: row.kind, evidence: JSON.parse(this.#queries.factEvidence.get(row.digest).evidence) },
      lane, this.#evaluationTrust, this.#mathematical);
    if (this.#reviewMemo.size >= 256) this.#reviewMemo.delete(this.#reviewMemo.keys().next().value);
    this.#reviewMemo.set(memoKey, assessed);
    diagnostics.reevaluated += 1;
    return assessed;
  }

  reviewTarget({ targetId, purposeId, permit, effects = null, frontier } = {}) {
    if (this.#activeRead) return held("reader-busy");
    const body = permit?.body;
    if (!validTarget(targetId) || !identifier(purposeId) || body?.session !== this.#session
        || body.cutDigest !== this.#cutDigest || body.targetId !== targetId || body.purposeId !== purposeId
        || !identifier(body.reservation) || !positive(body.issuedAtMs) || !positive(body.expiresAtMs)
        || body.expiresAtMs - body.issuedAtMs > permitLimitMs || !authorizedReview(permit, this.#capacity)
        || !this.#canRun(permit, "before-cut")) return held("capacity-held");
    // Review a single coherent snapshot so concurrent capture or rebinding
    // cannot selectively fill gaps during the check.
    let active = false;
    try {
      this.#open();
      this.#db.exec("BEGIN");
      active = true;
      const membership = this.#queries.cutMembership.all();
      if (!this.#manifests.size || membership.length !== this.#manifests.size || !membership.every(scope =>
        scope.complete === 1 && this.#manifests.get(key(scope.stream, scope.generation))?.scopeDigest === scope.manifest_digest)) {
        return held("cut-incomplete");
      }
      const rows = this.#queries.factsForTarget.all(targetId, purposeId, cutFactLimit + 1);
      if (rows.length > cutFactLimit) return held("cut-review-budget");
      const facts = [];
      let relatedBudget = cutFactLimit;
      const peerAuthority = new Map();
      const transitionConflicts = new Map();
      const achievementConflicts = new Map();
      const diagnostics = { reused: 0, reevaluated: 0 };
      for (const row of rows) {
        if (!this.#canRun(permit, "before-review-fact")) return held("capacity-held");
        const assessed = this.#currentFact(row, diagnostics);
        if (!assessed.work) continue;
        let targetConflict = false;
        if (frontier !== undefined && assessed.comparisonSource) {
          if (!transitionConflicts.has(row.transition)) {
            const peers = this.#queries.transitionPeers.all(row.transition, targetId, relatedBudget + 1);
            if (peers.length > relatedBudget) return held("cut-review-budget");
            relatedBudget -= peers.length;
            let conflict = false;
            for (const peer of peers) {
              if (!this.#canRun(permit, "before-review-fact")) return held("capacity-held");
              conflict ||= Boolean(this.#currentFact(peer, diagnostics).comparisonSource);
            }
            transitionConflicts.set(row.transition, conflict);
          }
          targetConflict = transitionConflicts.get(row.transition);
        } else if ((frontier === undefined || purposeId === mathematicalPurpose)
            && assessed.authenticated && assessed.result.resultDigest) {
          const peers = this.#queries.relatedFacts.all(targetId, row.work_id, purposeId, row.comparison, relatedBudget + 1);
          if (peers.length > relatedBudget) return held("cut-review-budget");
          relatedBudget -= peers.length;
          for (const peer of peers) {
            if (!this.#canRun(permit, "before-review-fact")) return held("capacity-held");
            if (!peerAuthority.has(peer.digest)) peerAuthority.set(peer.digest, this.#currentFact(peer, diagnostics).authenticated);
            targetConflict ||= peerAuthority.get(peer.digest);
          }
        }
        let achievementConflict = false;
        if (assessed.achievementDigest) {
          const key = assessed.achievementDigest + ":" + row.work_id;
          if (!achievementConflicts.has(key)) {
            const peers = this.#queries.achievementPeers.all(assessed.achievementDigest, row.work_id, relatedBudget + 1);
            if (peers.length > relatedBudget) return held("cut-review-budget");
            relatedBudget -= peers.length;
            let conflict = false;
            for (const peer of peers) {
              if (!this.#canRun(permit, "before-review-fact")) return held("capacity-held");
              const other = this.#currentFact(peer, diagnostics);
              conflict ||= other.authenticated && other.achievementDigest === assessed.achievementDigest;
            }
            achievementConflicts.set(key, conflict);
          }
          achievementConflict = achievementConflicts.get(key);
        }
        facts.push({ ...assessed, workId: assessed.work.workId, immutableConflict: row.immutable_conflict === 1,
          targetConflict, achievementConflict });
      }
      const address = { ...body, targetId, purposeId };
      const decisions = purposeId === mathematicalPurpose
        ? reviewMathematicalCut(facts, frontier, this.#effectAuthority, address)
        : frontier === undefined
          ? evaluateCut(facts, effects, this.#effectAuthority, address)
          : evaluateSemanticCut(facts, frontier, this.#effectAuthority, address);
      if (!this.#canRun(permit, "after-cut")) return held("capacity-held");
      return { state: "complete", cutDigest: this.#cutDigest, captured: 0, decisions, diagnostics };
    } catch (error) {
      if (typeof error.errcode === "number" && [5, 6].includes(error.errcode & 255)) return held("sink-busy");
      throw error;
    } finally {
      if (active) this.#db.exec("ROLLBACK");
    }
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
      rows = preparedPages.get(records);
      if (rows) {
        if (rows.length !== page.count || records.digest !== page.digest) return held("membership-conflict");
      } else {
        if (!Array.isArray(records) || records.length !== page.count) return held("membership-conflict");
        rows = [];
        for (const record of records) {
          if (!this.#canRun(permit, "before-capture")) return held("capacity-held");
          rows.push(capturedRecord(record));
        }
        if (capturedPageDigest(rows) !== page.digest) return held("membership-conflict");
      }
      if (manifest.lane === "historical" && rows.some(row => !row.locator.startsWith("fixture:"))) return held("historical-closed");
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
      q.beginScope.run(stream, generation, manifest.lane, manifest.scopeDigest, manifest.first);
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
