// Reviewed pilot scopes stay reserved across outages and rollback. No scoring here.
export type ShieldEnv = {
  SHIELD_SCOPES?: string;
  SHIELD?: { fetch(req: Request): Promise<Response> };
};
const id = /^[A-Za-z0-9_][A-Za-z0-9_.'-]{0,199}$/;
export function scopes(env: ShieldEnv) {
  if (env.SHIELD_SCOPES === undefined && !env.SHIELD) return new Set<string>();
  const items = (env.SHIELD_SCOPES ?? "").split(",");
  if (items.length > 100 || new Set(items).size !== items.length || !items.every(x => id.test(x))) throw Error("shield configuration");
  return new Set(items);
}

// Sibling proofs can close an ancestor or release escrow on a protected step.
// Conservatively reserve the entire reduction tree, never a string prefix.
function root(name: string) {
  return name.replace(/(?:\.R\d+(?:\.H[1-4])?)+$/, "");
}

export function reserved(set: Set<string>, name: string) {
  if (!set.size) return false;
  const tree = root(name);
  for (const scope of set) if (root(scope) === tree) return true;
  return false;
}

// Even an unrelated write needs a fresh acknowledgement while reservations are
// enabled. An older gateway or a partial deployment must not silently clear it.
async function guard(env: ShieldEnv, set: Set<string>, held: unknown[], ready: number[]) {
  const nonce = crypto.randomUUID();
  const result = await env.SHIELD?.fetch(new Request("https://shield.internal/hold", {
    method: "POST", redirect: "error", headers: { "content-type": "application/json" },
    body: JSON.stringify({ scopes: [...set].sort(), held, ready, nonce }),
  }));
  if (result?.status !== 204 || result.headers.get("x-shield-ack") !== nonce) throw Error("shield hold unavailable");
}

export async function verdictHeld(env: ShieldEnv, name: string, pr: number | null, receipt?: number) {
  try {
    const set = scopes(env);
    if (!set.size) return false;
    if (!id.test(name) || (pr === null && !Number.isSafeInteger(receipt))) return true;
    const blocked = reserved(set, name);
    const marker = { source: "verdict", id: name, pr, receipt: receipt ?? null };
    await guard(env, set, blocked ? [marker] : [], blocked || pr === null ? [] : [pr]);
    return blocked;
  } catch {
    return true;
  }
}

// Query receipt paths from D1, never the caller. A terminal queue flag would
// otherwise remove an unresolved obligation from the periodic owed sweep.
export async function queueHolds(env: ShieldEnv, rows: { seq: number; path: string }[]) {
  const set = scopes(env);
  if (!set.size) return new Set<number>();
  await guard(env, set, [], []);
  const blocked = new Set<number>();
  for (const { seq, path } of rows) {
    const name = path.match(/^(?:proofs|statements|reductions)\/([^/]+)\.lean$/)?.[1];
    if (!name || reserved(set, name)) blocked.add(seq);
  }
  return blocked;
}

// The ledger writer advances a single cursor. Save every held entry durably before
// acknowledging a mixed batch. Reposts are intentionally idempotent.
export async function partitionLedger<T extends { id: string; path: string; pr: number }>(env: ShieldEnv, entries: T[]) {
  const set = scopes(env);
  if (!set.size) return { ready: entries, held: 0 };
  const ready: T[] = [], held: T[] = [];
  for (const e of entries) {
    const name = e.path.replace(/^[^/]+\//, "").replace(/\.lean$/, "");
    if (e.id !== name) throw Error("shield member mismatch");
    (reserved(set, name) ? held : ready).push(e);
  }
  await guard(env, set, held, ready.map(e => e.pr));
  return { ready, held: held.length };
}

export async function forward(req: Request, env: ShieldEnv) {
  const headers = { "cache-control": "private, no-store", "x-robots-tag": "noindex, nofollow",
    "x-content-type-options": "nosniff", "content-type": "application/json", "content-security-policy": "default-src 'none'" };
  try {
    const set = scopes(env);
    if (set.size && env.SHIELD) {
      // Fixed path. Never forward cookies, user headers, credentials, or an arbitrary upstream URL.
      const target = new URL("https://shield.internal/api/shield");
      target.search = new URL(req.url).search;
      const upstream = new Request(target, { method: req.method, body: req.body, redirect: "error",
        headers: { "content-type": "application/json", "x-shield-scopes": [...set].sort().join(",") },
        ...(req.body ? { duplex: "half" } : {}) });
      const result = await env.SHIELD.fetch(upstream);
      if (result.status === 200 && result.headers.get("content-type")?.split(";")[0] === "application/json")
        return new Response(result.body, { status: 200, headers });
      await result.body?.cancel();
      if (result.status >= 400 && result.status <= 599)
        return Response.json({ error: "protected_request_failed" }, { status: result.status, headers });
    }
  } catch { /* never include an upstream error */ }
  return Response.json({ error: "protected_intake_unavailable" }, { status: 503, headers });
}

export function publicCounts(value: unknown) {
  const x = value as Record<string,number> | null;
  if (!x || !["pending","checking","verified","published"].every(k => Number.isSafeInteger(x[k]) && x[k] >= 0)) return null;
  return { pending: x.pending, checking: x.checking, verified: x.verified, published: x.published };
}
