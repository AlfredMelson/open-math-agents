import { guarded, json } from "@/lib/desk";
import { submitStore } from "@/lib/submitenv";
import { publicReceipt } from "@/lib/submitcore";

/** Keep the signed manifest, contributor-supplied descriptions and checker output private. */
async function get(_req: Request, ctx: { params: Promise<{ id: string }> }) {
  const store = submitStore();
  if (!store) return json({ error: "submissions_not_enabled" }, 503);
  const id = (await ctx.params).id;
  if (!/^[0-9a-f]{24}$/.test(id)) return json({ error: "not_found" }, 404);
  const s = await store.submission(id);
  return s ? json({ id, handle: s.handle, received_at: s.received_at, receipts: s.receipts.map(publicReceipt) })
    : json({ error: "not_found" }, 404);
}
export const GET = (req: Request, ctx: { params: Promise<{ id: string }> }) => guarded((r) => get(r, ctx), { sensitive: true })(req);
