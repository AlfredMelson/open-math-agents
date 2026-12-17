import type { D1Like } from "./submitstore";
import type { EvidenceInput, VerifiedFile } from "./contribution-evidence";

// Opt-in, isolated evidence window. No route calls this module.
// Never accept HTTP request bodies as verified decisions or as an inventory.
export const EVIDENCE_SCHEMA = `CREATE TABLE IF NOT EXISTS sub_evidence_v2 (
  digest TEXT PRIMARY KEY NOT NULL, body TEXT NOT NULL
)`;

// A projected scalar must never smuggle a nested payload into the table.
function scalars<T extends object>(fields: T): T {
  for (const value of Object.values(fields)) {
    if (value != null && typeof value !== "string" && typeof value !== "boolean" && !Number.isFinite(value))
      throw Error("Expected scalar evidence");
  }
  return fields;
}

function facts(f: VerifiedFile["facts"]) {
  const { A01: a, B01: b, E01: e } = f;
  if (Object.keys(f).some(k => !["A01", "B01", "E01"].includes(k))) throw Error("Unknown evidence type");
  if (e?.history != null && !Array.isArray(e.history))
    throw Error("Expected proof lengths");
  return {
    A01: a && scalars({ priorityRef: a.priorityRef, open: a.open, first: a.first, direct: a.direct }),
    B01: b && scalars({ beforeRef: b.beforeRef, afterRef: b.afterRef, before: b.before, after: b.after, first: b.first }),
    E01: e && {
      ...scalars({ parentBlob: e.parentBlob, scopeRef: e.scopeRef, metric: e.metric, complete: e.complete,
        sameMetric: e.sameMetric, sameScope: e.sameScope }),
      history: e.history && scalars([...e.history]),
    },
  };
}

// Preserve invalid handles for review. Unicode case folding can turn K into k.
function storedHandle(handle: string) {
  if (typeof handle !== "string") throw Error("Expected a string handle");
  return /[\u0080-\uffff]/.test(handle) ? handle : handle.toLowerCase();
}

// Copy only the fields used by the mapper. No PR body, signatures or source text.
function project({ delivery: { pr, receipt: r, blob }, verified: v }: EvidenceInput): EvidenceInput {
  for (const record of [r, v]) {
    if (record != null && (typeof record !== "object" || Array.isArray(record)))
      throw Error("Expected a receipt or decision record");
  }
  if (v && !Array.isArray(v.actors))
    throw Error("Expected an actor list");
  if (!Array.isArray(pr.files) || pr.files.length !== 1) throw Error("Expected one file verdict");
  const { filename, status } = pr.files[0];
  const delivery = {
    pr: { ...scalars({ merged: pr.merged, base: pr.base, mergeSha: pr.mergeSha, url: pr.url,
      handle: storedHandle(pr.handle) }), files: [scalars({ filename, status })] },
    receipt: r ? scalars({ seq: r.seq, state: r.state, landedSha: r.landedSha, path: r.path,
      gitBlob: r.gitBlob, handle: storedHandle(r.handle) }) : null,
    ...scalars({ blob }),
  };
  const verified = v ? {
    ...scalars({ source: v.source, revision: v.revision, path: v.path, status: v.status, handle: storedHandle(v.handle),
      blob: v.blob, accepted: v.accepted, work: v.work, target: v.target }),
    actors: scalars([...v.actors]).sort(), ...scalars({ decision: v.decision }), facts: facts(v.facts),
  } : null;
  return { delivery, verified };
}

async function encode(body: string) {
  const hash = await crypto.subtle.digest("SHA-256", new TextEncoder().encode(body));
  const digest = Array.from(new Uint8Array(hash), b => b.toString(16).padStart(2, "0")).join("");
  return { digest, body };
}

// A receipt and a PR are separate sources. Never count inserts as contributions.
export async function appendEvidence(db: D1Like, inputs: readonly EvidenceInput[]) {
  const bodies = inputs.map(input => JSON.stringify(project(input)));
  const rows = await Promise.all([...new Set(bodies)].map(encode));
  if (rows.length) await db.batch(rows.map(({ digest, body }) =>
    db.prepare("INSERT INTO sub_evidence_v2(digest,body) VALUES(?,?) ON CONFLICT(digest) DO NOTHING")
      .bind(digest, body)));
  // Return one key per input even when several deliveries shared an insert.
  const keys = new Map(rows.map(row => [row.body, row.digest]));
  return bodies.map(body => keys.get(body)!);
}

// One small closed inventory for the whole table. The expected digests must
// come from an independent checkpoint. Reject partial reads and unknown versions.
export async function readEvidence(db: D1Like, expected: readonly string[]): Promise<EvidenceInput[]> {
  const remaining = new Set(expected);
  if (remaining.size !== expected.length) throw Error("Repeated inventory key");
  const { results } = await db.prepare("SELECT digest,body FROM sub_evidence_v2 ORDER BY digest LIMIT ?")
    .bind(expected.length + 1).all<{ digest: string; body: string }>();
  if (results.length !== remaining.size) throw Error("Incomplete or unexpected evidence");
  const rows = await Promise.all(results.map(async ({ digest, body }) => {
    if (!remaining.delete(digest)) throw Error("Unknown evidence");
    const row: EvidenceInput = JSON.parse(body);
    const check = await encode(JSON.stringify(project(row)));
    if (check.digest !== digest || check.body !== body) throw Error("Invalid evidence digest");
    return row;
  }));
  // A null binding means evidence has not arrived. Explicit disagreements
  // remain in the snapshot for the mapper to hold.
  const bound = new Set(rows.filter(r => r.verified).map(r => JSON.stringify(r.delivery)));
  return rows.filter(r => r.verified || !bound.has(JSON.stringify(r.delivery)));
}
