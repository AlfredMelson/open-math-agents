import { notFound } from "next/navigation";
import { CurrentCut } from "@/components/recognition/Overlays";
import { RecordList, recognitionUnavailable } from "@/components/recognition/Presentation";
import styles from "@/components/recognition/Recognition.module.css";
import { parseSelector, selectorParams, statusLabels } from "@/lib/recognition/read-model";
import { readRecognition, recognitionEnabled } from "@/lib/recognition/read";

export const dynamic = "force-dynamic";
export const metadata = { title: "Contribution records", robots: { index: false, follow: false } };

type Query = Record<string, string | string[] | undefined>;

export default async function Contributions({ searchParams }: { searchParams: Promise<Query> }) {
  if (!recognitionEnabled()) notFound();
  const query = new URLSearchParams();
  for (const [key, values] of Object.entries(await searchParams)) {
    for (const value of [values ?? []].flat()) query.append(key, value);
  }
  // An empty filter is the form's “All statuses” option.
  if (query.getAll("status").length === 1 && query.get("status") === "") query.delete("status");
  const selector = parseSelector(query);
  const result = selector && selector.view !== "work" ? await readRecognition(selector) : null;
  const restart = selector ? `/contributions?${selectorParams({ ...selector, cursor: undefined })}` : "/contributions";

  return <main className={`wrap prose ${styles.page}`}>
    <h1>Contribution records</h1>
    <p>Find research, reusable results and independently reviewed contributions. <a href="/contributions/guide">Read the Points Guide</a>.</p>
    {selector?.view === "list" && <form className={styles.filters} action="/contributions" role="search" aria-label="Search contribution records">
      <label>Search contributions<input className="input" type="search" name="q" maxLength={96} defaultValue={selector.q ?? ""} /></label>
      <label>Status<select className="select" name="status" defaultValue={selector.status ?? ""}>
        <option value="">All statuses</option>
        {Object.entries(statusLabels).map(([id, label]) => <option key={id} value={id}>{label}</option>)}
      </select></label>
      <button className="btn" type="submit">Search</button>
    </form>}
    {selector?.id && selector.view !== "work" && <p className={styles.meta}>{selector.id} · <a href="/contributions">Clear scope</a></p>}
    {!result || !selector ? <p className="callout" role="status">Invalid contribution filter. <a href="/contributions">Clear filters</a>.</p>
      : result.status === "stale-cursor" ? <p className="callout" role="status">These records have changed. <a href={restart}>Start from the first page</a>.</p>
      : result.status !== "available" ? <p className="callout" role="status">{recognitionUnavailable}</p>
      : <CurrentCut cut={result.snapshot.cut} query={selectorParams(selector).toString()}>
        <RecordList records={result.snapshot.records} mode={result.snapshot.mode} />
        {result.snapshot.nextCursor && <nav className={styles.links} aria-label="Contribution results pages">
          {selector.cursor && <a href={restart}>First page</a>}
          <a href={`/contributions?${selectorParams({ ...selector, cursor: result.snapshot.nextCursor })}`} rel="next">Next page</a>
        </nav>}
      </CurrentCut>}
  </main>;
}
