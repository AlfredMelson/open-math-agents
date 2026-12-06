import Link from "@/components/Link";
import { notFound } from "next/navigation";
import { segment } from "@/lib/params";
import { CurrentCut } from "@/components/recognition/Overlays";
import { formatRecognitionPoints, recognitionDate, recognitionUnavailable } from "@/components/recognition/Presentation";
import styles from "@/components/recognition/Recognition.module.css";
import { accountingLabels, parseSelector, selectorParams, statusLabels } from "@/lib/recognition/read-model";
import { readRecognition } from "@/lib/recognition/read";

export const dynamic = "force-dynamic";
export const metadata = { title: "Contribution record", robots: { index: false, follow: false } };

export default async function Contribution({ params }: { params: Promise<{ workId: string }> }) {
  const id = segment((await params).workId);
  const selector = parseSelector(new URLSearchParams({ view: "work", id }));
  if (!selector) notFound();
  const result = await readRecognition(selector);
  if (result.status === "missing" || result.status === "disabled") notFound();
  if (result.status !== "available") return <main className={`wrap prose ${styles.page}`}>
    <h1>Contribution record</h1><p className="callout" role="status">{recognitionUnavailable}</p>
    <a href="/contributions">Back to contribution records</a>
  </main>;
  const [work] = result.snapshot.records;
  if (!work) notFound();
  const valuation = work.valuation;

  return <main className={`wrap prose ${styles.page}`}>
    <nav className={styles.links} aria-label="Contribution navigation">
      <a href="/contributions">Contribution records</a>
    </nav>
    <CurrentCut cut={result.snapshot.cut} query={selectorParams(selector).toString()}>
      {work.provenance === "synthetic" && <p className={styles.meta}>Synthetic evidence</p>}
      <h1>{work.title}</h1>
      <p>{work.summary}</p>
      <dl className={styles.facts}>
        <dt>Mathematical target</dt><dd><Link href={`/p/${encodeURIComponent(work.targetId)}`}>{work.targetId}</Link></dd>
        <dt>Category</dt><dd>{work.category.title} <code>{work.category.id}</code></dd>
        <dt>Evidence recorded</dt><dd><time dateTime={work.capturedAt}>{recognitionDate(work.capturedAt)}</time></dd>
        <dt>Attribution</dt><dd>{work.contributors.length ? <ul>{work.contributors.map(person => <li key={person.id}>
          <Link href={`/a/${encodeURIComponent(person.handle)}`}>@{person.handle}</Link> · {person.role}
        </li>)}</ul> : "Public attribution is pending."}</dd>
        <dt>Status</dt><dd>{statusLabels[work.status]}</dd>
        {result.snapshot.mode === "recognition" && <>
          <dt>Hypothetical valuation</dt><dd>{valuation ? <><strong>{formatRecognitionPoints(valuation.amountMinor)} Contribution Points</strong> · {valuation.band[0].toUpperCase() + valuation.band.slice(1)}</>
            : "No current valuation."}</dd>
          <dt>Accounting</dt><dd>{accountingLabels[work.accounting]}</dd>
          <dt>Earned Contribution Points</dt><dd>None. No award was issued.</dd>
        </>}
      </dl>
      {valuation && <section aria-labelledby="rule-explanation">
        <h2 id="rule-explanation">How the rule reached this result</h2>
        {valuation.explanation.length > 0 && <dl className={styles.facts}>{valuation.explanation.map(({ label, detail }, index) =>
          <div key={`${label}:${index}`} className={styles.factRow}><dt>{label}</dt><dd>{detail}</dd></div>)}</dl>}
        <p>Hypothetical shares</p>
        <ul>{valuation.allocations.map(allocation => {
          const contributor = work.contributors.find(person => person.id === allocation.contributorId);
          return <li key={allocation.contributorId}>@{contributor?.handle} · {formatRecognitionPoints(allocation.amountMinor)}</li>;
        })}</ul>
        <p className={styles.meta}>Rule <code>{valuation.ruleId}</code> · Policy <code>{valuation.policyRevision}</code></p>
        <details className={styles.disclosure}>
          <summary>Decision references</summary>
          <p className={styles.meta}>Policy <code>{valuation.policyDigest}</code></p>
          <p className={styles.meta}>Evidence <code>{valuation.evidenceDigest}</code></p>
          <p className={styles.meta}>Result <code>{valuation.resultDigest}</code></p>
        </details>
      </section>}
      <details className={styles.disclosure}>
        <summary>Evidence and scope</summary>
        {work.evidence.length ? <ul>{work.evidence.map(item => <li key={item.id}>
          <strong>{item.url ? <a href={item.url} rel="noreferrer">{item.label}</a> : item.label}</strong>. {item.summary}
        </li>)}</ul> : <p>No public evidence references are available.</p>}
      </details>
      <p><a href="/contributions/guide#corrections">Corrections and appeals</a></p>
    </CurrentCut>
  </main>;
}
