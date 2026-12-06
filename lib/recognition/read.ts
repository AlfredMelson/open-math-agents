import "server-only";

import { selectorParams, validateSnapshot } from "./read-model";
import type { Selector, Snapshot } from "./read-model";

type Read = { status: "available"; snapshot: Snapshot } | { status: "disabled" | "unavailable" | "missing" | "stale-cursor" };

export const recognitionEnabled = () => process.env.LTS_RECOGNITION_READ_ENABLED === "1";

async function boundedJSON(response: Response) {
  const limit = 384 * 1024;
  if (!response.headers.get("content-type")?.toLowerCase().startsWith("application/json") ||
      Number(response.headers.get("content-length")) > limit || !response.body) return null;
  const reader = response.body.getReader();
  const decoder = new TextDecoder("utf-8", { fatal: true });
  let size = 0;
  let contents = "";
  try {
    for (;;) {
      const { done, value } = await reader.read();
      if (done) break;
      size += value.byteLength;
      if (size > limit) return null;
      contents += decoder.decode(value, { stream: true });
    }
    return JSON.parse(contents + decoder.decode());
  } finally {
    void reader.cancel().catch(() => undefined);
    reader.releaseLock();
  }
}

export async function readRecognition(selector: Selector): Promise<Read> {
  if (!recognitionEnabled()) return { status: "disabled" };
  const token = process.env.LTS_RECOGNITION_READ_TOKEN ?? "";
  if (!/^[a-f0-9]{64}$/u.test(token)) return { status: "unavailable" };
  try {
    const origin = new URL(process.env.LTS_RECOGNITION_READ_ORIGIN ?? "");
    if (origin.username || origin.password || origin.search || origin.hash || origin.pathname !== "/" ||
        (origin.protocol !== "https:" && !(origin.protocol === "http:" && origin.hostname === "127.0.0.1" && origin.port))) {
      return { status: "unavailable" };
    }
    const url = new URL("/recognition/v1/records", origin);
    url.search = selectorParams(selector).toString();
    const response = await fetch(url, { headers: { authorization: `Bearer ${token}` },
      cache: "no-store", redirect: "manual", signal: AbortSignal.timeout(900) });
    if (response.status === 404 && selector.view === "work") return { status: "missing" };
    if (response.status === 409 && selector.cursor) return { status: "stale-cursor" };
    if (response.status !== 200) return { status: "unavailable" };
    const snapshot = validateSnapshot(await boundedJSON(response), selector, Date.now());
    if (!snapshot) return { status: "unavailable" };
    if (selector.view === "work" && snapshot.records.length === 0) return { status: "missing" };
    return { status: "available", snapshot };
  } catch {
    return { status: "unavailable" };
  }
}
