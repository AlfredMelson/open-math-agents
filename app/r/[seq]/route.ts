import { NextResponse } from "next/server";
import { guarded, json } from "@/lib/desk";
import { publicReceipt } from "@/lib/submitcore";
import { submitStore } from "@/lib/submitenv";

async function get(_req: Request, ctx: { params: Promise<{ seq: string }> }) {
  const store = submitStore();
  if (!store) return json({ error: "submissions_not_enabled" }, 503);
  const seq = Number((await ctx.params).seq);
  if (!Number.isSafeInteger(seq) || seq <= 0) return json({ error: "bad_request" }, 400);
  const [r] = await store.receiptsAfter(seq - 1, 1);
  if (!r || r.seq !== seq) return json({ error: "no_such_receipt" }, 404);
  return NextResponse.json({ ...publicReceipt(r), submission: `/api/submissions/${r.submission}` },
    { headers: { "Access-Control-Allow-Origin": "*", "Cache-Control": "public, max-age=30" } });
}
export const GET = (req: Request, ctx: { params: Promise<{ seq: string }> }) => guarded((r) => get(r, ctx), { sensitive: true })(req);
