import { parseSelector } from "@/lib/recognition/read-model";
import { readRecognition, recognitionEnabled } from "@/lib/recognition/read";

export const dynamic = "force-dynamic";

const headers = { "cache-control": "private, no-store", "x-robots-tag": "noindex, nofollow" };

export async function GET(request: Request) {
  if (!recognitionEnabled()) return Response.json({ error: "Unavailable" }, { status: 404, headers });
  const query = new URL(request.url).searchParams;
  const checks = query.getAll("check");
  const checkCut = checks.length === 1 && checks[0] === "1";
  query.delete("check");
  const selector = parseSelector(query);
  if (!selector || (checks.length > 0 && !checkCut) ||
      (!checkCut && ((selector.view !== "target" && selector.view !== "contributor") || selector.cursor || selector.limit > 4))) {
    return Response.json({ error: "Invalid recognition query" }, { status: 400, headers });
  }
  // The cut identifies the whole publication. Replaying a search or cursor is unnecessary.
  const result = await readRecognition(checkCut ? { view: selector.view, id: selector.id, limit: 1 } : selector);
  if (result.status === "available") return Response.json(checkCut ? { cut: result.snapshot.cut } : result.snapshot, { headers });
  const status = result.status === "stale-cursor" ? 409 : result.status === "missing" ? 404 : 503;
  return Response.json({ error: "Unavailable" }, { status, headers });
}
