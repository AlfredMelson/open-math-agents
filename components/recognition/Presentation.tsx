import Link from "@/components/Link";
import { statusLabels } from "@/lib/recognition/read-model";
import type { RecognitionRecord, Snapshot } from "@/lib/recognition/read-model";
import styles from "./Recognition.module.css";

const dateFormat = new Intl.DateTimeFormat("en", { dateStyle: "medium", timeZone: "UTC" });
const pointFormat = new Intl.NumberFormat("en-US", { minimumFractionDigits: 2, maximumFractionDigits: 2 });
export const recognitionDate = (iso: string) => dateFormat.format(new Date(iso));
export const formatRecognitionPoints = (minor: number) => pointFormat.format(minor / 100);
export const contributionHref = (id: string) => `/contributions/${encodeURIComponent(id)}`;
export const recognitionUnavailable = "Contribution records are temporarily unavailable.";

export function RecordList({ records, mode }: { records: RecognitionRecord[]; mode: Snapshot["mode"] }) {
  if (!records.length) return <p>No public records match this view.</p>;
  return <ul className={styles.records}>
    {records.map(work => <li key={work.id}>
      <Link href={contributionHref(work.id)}><strong>{work.title}</strong></Link>
      <p className={styles.meta}>{statusLabels[work.status]}
        {mode === "recognition" && <> · {work.category.title}</>}
        {work.provenance === "synthetic" && <> · Synthetic evidence</>}
        {work.contributors.map(person => <span key={person.id}> · <Link href={`/a/${encodeURIComponent(person.handle)}`}>@{person.handle}</Link></span>)}
      </p>
    </li>)}
  </ul>;
}
