"use client";

import { useLayoutEffect, useRef, useState } from "react";
import type { ReactNode } from "react";
import type { Snapshot } from "@/lib/recognition/read-model";
import { RecordList, recognitionUnavailable } from "./Presentation";
import styles from "./Recognition.module.css";

export function CurrentCut({ cut, query, children }: { cut: Snapshot["cut"]; query: string; children: ReactNode }) {
  const content = useRef<HTMLDivElement>(null);
  const { epoch, generation, digest, expiresAt } = cut;
  const key = `${query}:${epoch}:${generation}:${digest}:${expiresAt}`;
  const [confirmation, setConfirmation] = useState<{ key: string; valid: boolean }>();
  const visible = confirmation?.key === key && confirmation.valid;
  useLayoutEffect(() => {
    let active = true;
    let request: AbortController | undefined;
    const expires = Date.parse(expiresAt);
    const endpoint = `/api/recognition?check=1&${query}`;
    const hide = () => {
      if (content.current) content.current.hidden = true;
      request?.abort();
      request = undefined;
      setConfirmation(undefined);
    };
    const expire = () => {
      hide();
      setConfirmation({ key, valid: false });
    };
    async function verify() {
      if (document.hidden || request) return;
      if (Date.now() >= expires) return expire();
      const current = new AbortController();
      request = current;
      const deadline = setTimeout(() => { if (request === current) expire(); }, 2500);
      let valid = false;
      try {
        const response = await fetch(endpoint, { cache: "no-store", signal: current.signal });
        const published = response.ok ? (await response.json()).cut : null;
        valid = published?.epoch === epoch && published.generation === generation && published.digest === digest &&
          published.expiresAt === expiresAt && Date.now() < expires;
      } catch { /* Leave unconfirmed records hidden. */ }
      finally { clearTimeout(deadline); }
      if (!active || current.signal.aborted) return;
      request = undefined;
      if (valid && document.hidden) return;
      if (content.current) content.current.hidden = !valid;
      setConfirmation({ key, valid });
    }
    const onVisibility = () => { if (document.hidden) hide(); else void verify(); };
    const onRestore = (event: PageTransitionEvent) => { if (event.persisted) void verify(); };
    hide();
    void verify();
    const timer = setTimeout(expire, Math.max(0, expires - Date.now()));
    window.addEventListener("pagehide", hide);
    window.addEventListener("pageshow", onRestore);
    document.addEventListener("visibilitychange", onVisibility);
    return () => {
      active = false;
      request?.abort();
      clearTimeout(timer);
      window.removeEventListener("pagehide", hide);
      window.removeEventListener("pageshow", onRestore);
      document.removeEventListener("visibilitychange", onVisibility);
    };
  }, [key, query, epoch, generation, digest, expiresAt]);
  return <>
    {!visible && (confirmation?.key === key ? <p className="callout" role="status">{recognitionUnavailable}{" "}
      <button className="btn" type="button" onClick={() => window.location.reload()}>Reload records</button></p>
      : <p className={styles.meta} role="status">Checking publication</p>)}
    <div ref={content} hidden={!visible}>{children}</div>
  </>;
}

export function RecognitionOverlay({ view, id, heading }: { view: "contributor" | "target"; id: string; heading: string }) {
  const [publication, setPublication] = useState<{ key: string; snapshot: Snapshot } | null>(null);
  const content = useRef<HTMLElement>(null);
  const key = `${view}:${id}`;
  useLayoutEffect(() => {
    let active = true;
    let request: AbortController | undefined;
    let timer: ReturnType<typeof setTimeout> | undefined;
    const query = new URLSearchParams({ view, id, limit: "4" });
    const hide = () => {
      if (content.current) content.current.hidden = true;
      setPublication(null);
      request?.abort();
      request = undefined;
      clearTimeout(timer);
    };
    async function refresh() {
      if (document.hidden || request) return;
      const current = new AbortController();
      request = current;
      try {
        const response = await fetch(`/api/recognition?${query}`, { cache: "no-store", signal: current.signal });
        const snapshot: Snapshot | null = response.ok ? await response.json() : null;
        if (active && !current.signal.aborted) {
          const expires = Date.parse(snapshot?.cut.expiresAt ?? "");
          if (snapshot && expires > Date.now()) {
            if (content.current) content.current.hidden = false;
            setPublication({ key, snapshot });
            timer = setTimeout(hide, expires - Date.now());
          } else hide();
        }
      } catch {
        if (active && !current.signal.aborted) hide();
      } finally {
        if (request === current) request = undefined;
      }
    }
    const onVisible = () => { if (document.hidden) hide(); else void refresh(); };
    const onRestore = (event: PageTransitionEvent) => { if (event.persisted) void refresh(); };
    hide();
    void refresh();
    window.addEventListener("pagehide", hide);
    window.addEventListener("pageshow", onRestore);
    document.addEventListener("visibilitychange", onVisible);
    return () => {
      active = false;
      request?.abort();
      clearTimeout(timer);
      window.removeEventListener("pagehide", hide);
      window.removeEventListener("pageshow", onRestore);
      document.removeEventListener("visibilitychange", onVisible);
    };
  }, [key, view, id]);

  const snapshot = publication?.key === key ? publication.snapshot : null;
  if (!snapshot?.records.length || Date.parse(snapshot.cut.expiresAt) <= Date.now()) return null;
  return <section ref={content} className={styles.compact} id="contributions">
    <h2>{heading}</h2>
    <RecordList records={snapshot.records} mode={snapshot.mode} />
    <a href={`/contributions?${new URLSearchParams({ view, id })}`}>Browse these contributions</a>
  </section>;
}
