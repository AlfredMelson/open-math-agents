// Reviewed pilot scopes stay reserved across outages and rollback. No scoring here.
export type ShieldEnv = {
  SHIELD_SCOPES?: string;
  SHIELD?: { fetch(req: Request): Promise<Response> };
};
const id = /^[A-Za-z0-9_][A-Za-z0-9_.'-]{0,199}$/;
export function scopes(env: ShieldEnv) {
  if (env.SHIELD_SCOPES === undefined && !env.SHIELD) return new Set<string>();
  const items = (env.SHIELD_SCOPES ?? "").split(",");
  if (items.length > 100 || !items.every(x => id.test(x))) throw Error("shield configuration");
  return new Set(items);
}
export function reserved(set: Set<string>, name: string) {
  if (!set.size) return false;
  while (!set.has(name)) {
    const parent = name.replace(/\.R\d+(?:\.H[1-4])?$/, "");
    if (parent === name) return false;
    name = parent;
  }
  return true;
}

// The ledger writer advances a single cursor. Save every held entry durably before
// acknowledging a mixed batch. Reposts are intentionally idempotent.
export async function partitionLedger<T extends { id: string; path: string }>(env: ShieldEnv, entries: T[]) {
  const set = scopes(env);
  const ready: T[] = [], held: T[] = [];
  for (const e of entries) {
    const name = e.path.replace(/^[^/]+\//, "").replace(/\.lean$/, "");
    (reserved(set, name) || reserved(set, e.id) ? held : ready).push(e);
  }
  if (held.length) {
    const result = await env.SHIELD?.fetch(new Request("https://shield.internal/hold", {
      method: "POST", body: JSON.stringify(held), headers: { "content-type": "application/json" }, redirect: "error",
    }));
    if (result?.status !== 204) throw Error("shield hold unavailable");
  }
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
