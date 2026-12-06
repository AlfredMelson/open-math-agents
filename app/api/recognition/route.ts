import { parseSelector } from "@/lib/recognition/read-model";
import { readRecognition, recognitionEnabled } from "@/lib/recognition/read";

export const dynamic = "force-dynamic";

const headers = { "cache-control": "private, no-store", "x-robots-tag": "noindex, nofollow" };

export async function GET(request: Request) {
  if (!recognitionEnabled()) return Response.json({ error: "Unavailable" }, { status: 404, headers });
  const selector = parseSelector(new URL(request.url).searchParams);
  if (!selector || (selector.view !== "target" && selector.view !== "contributor") || selector.cursor || selector.limit > 4) {
    return Response.json({ error: "Invalid recognition query" }, { status: 400, headers });
  }
  const result = await readRecognition(selector);
  return result.status === "available" ? Response.json(result.snapshot, { headers })
    : Response.json({ error: "Unavailable" }, { status: 503, headers });
}
