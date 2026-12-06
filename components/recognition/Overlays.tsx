"use client";

import { useEffect, useState } from "react";
import type { ReactNode } from "react";
import Link from "@/components/Link";
import type { Snapshot } from "@/lib/recognition/read-model";
import { RecordList, recognitionUnavailable } from "./Presentation";
import styles from "./Recognition.module.css";

export function CurrentCut({ expiresAt, children }: { expiresAt: string; children: ReactNode }) {
  const [expires, setExpires] = useState<string>();
  useEffect(() => {
    const timer = setTimeout(() => setExpires(expiresAt), Math.max(0, Date.parse(expiresAt) - Date.now()));
    return () => clearTimeout(timer);
  }, [expiresAt]);
  return expires === expiresAt ? <p className="callout" role="status">{recognitionUnavailable}</p> : children;
}

export function RecognitionOverlay({ view, id, heading }: { view: "contributor" | "target"; id: string; heading: string }) {
  const [publication, setPublication] = useState<{ key: string; snapshot: Snapshot } | null>(null);
  const key = `${view}:${id}`;
  useEffect(() => {
    let active = true;
    let request: AbortController | undefined;
    const query = new URLSearchParams({ view, id, limit: "4" });
    async function refresh() {
      request?.abort();
      const current = new AbortController();
      request = current;
      try {
        const response = await fetch(`/api/recognition?${query}`, { cache: "no-store", signal: current.signal });
        const snapshot: Snapshot | null = response.ok ? await response.json() : null;
        if (active && !current.signal.aborted) setPublication(snapshot ? { key, snapshot } : null);
      } catch {
        if (active && !current.signal.aborted) setPublication(null);
      }
    }
    const onVisible = () => { if (!document.hidden) void refresh(); };
    void refresh();
    document.addEventListener("visibilitychange", onVisible);
    return () => {
      active = false;
      request?.abort();
      document.removeEventListener("visibilitychange", onVisible);
    };
  }, [key, view, id]);

  const snapshot = publication?.key === key ? publication.snapshot : null;
  if (!snapshot?.records.length || Date.parse(snapshot.cut.expiresAt) <= Date.now()) return null;
  return <section className={styles.compact} id="contributions">
    <h2>{heading}</h2>
    <CurrentCut expiresAt={snapshot.cut.expiresAt}>
      <RecordList records={snapshot.records} mode={snapshot.mode} />
      <Link href={`/contributions?${new URLSearchParams({ view, id })}`}>Browse these contributions</Link>
    </CurrentCut>
  </section>;
}
