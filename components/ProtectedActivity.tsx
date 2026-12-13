"use client";
import { useEffect, useState } from "react";
import { publicCounts } from "@/lib/shield";

export default function ProtectedActivity({ problem }: { problem: string }) {
  const [data, setData] = useState<{ problem: string; counts: ReturnType<typeof publicCounts>; ids: string[] }>();
  useEffect(() => {
    const controller = new AbortController();
    const get = async (group: string) => {
      const r = await fetch(`/api/shield?${group}=${encodeURIComponent(problem)}`,
        { signal: controller.signal, cache: "no-store", credentials: "omit" });
      if (!r.ok) throw Error();
      return r.json();
    };
    (async () => {
      const counts = publicCounts(await get("problem"));
      const ids = counts?.published ? await get("releases") : [];
      if (!Array.isArray(ids) || !ids.every(x => typeof x === "string" && /^[a-f0-9]{64}$/.test(x))) throw Error();
      if (!controller.signal.aborted) setData({ problem, counts, ids });
    })().catch(() => { if (!controller.signal.aborted) setData({ problem, counts: null, ids: [] }); });
    return () => controller.abort();
  }, [problem]);
  if (data?.problem !== problem) return null;
  const c = data.counts;
  if (!c) return <p role="status">Protected submission counts are unavailable.</p>;
  if (!Object.values(c).some(Boolean)) return null;
  return <section aria-label="Protected submissions">
    <p role="status"><strong>Protected submissions</strong> · {c.pending} awaiting review · {c.checking} checking ·{" "}
      {c.verified} passed automated checks · {c.published} published</p>
    <p>Pending files are private. Publication requires independent source review. Check order does not decide priority.</p>
    {c.published > data.ids.length && <p>Showing the latest {data.ids.length} releases.</p>}
    {data.ids.length > 0 && <ul>{data.ids.map((id,i) => <li key={id}>
      <a href={`/api/shield?published=${id}`}>Published package {i+1} (JSON)</a>
    </li>)}</ul>}
  </section>;
}
