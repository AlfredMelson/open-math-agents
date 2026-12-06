import { notFound } from "next/navigation";
import { pointsV2, utilityOf } from "@/lib/points";
import { finalCategories, finalBands, finalPolicy } from "@/lib/recognition/policy/final-guide";
import automatedPolicy from "@/lib/recognition/automated/policy.json" with { type: "json" };
import automatedSeal from "@/lib/recognition/automated/policy.seal.json" with { type: "json" };
import registeredBlockerPolicy from "@/lib/recognition/remediation/policy.json" with { type: "json" };
import transferEvidencePolicy from "@/lib/recognition/implementation/transfer-policy.json" with { type: "json" };
import { recognitionEnabled } from "@/lib/recognition/read";
import styles from "@/components/recognition/Recognition.module.css";
import type { ReactNode } from "react";

export const metadata = { title: "Points guide", robots: { index: false, follow: false } };
export const dynamic = "force-dynamic";

const targetExamples = [
  { title: "Warm-up", id: "fixture-guide-warmup", kind: "warmup", difficulty: 10, fame: 10 },
  { title: "Known result", id: "fixture-guide-known", kind: "known", difficulty: 40, fame: 40 },
  { title: "Open problem", id: "fixture-guide-open", kind: "open", difficulty: 60, fame: 40 },
] as const;
const materiality = {
  limited: "A useful, narrowly scoped improvement or meaningful additional assurance.",
  substantive: "A meaningful advance in a specific argument, result, decision, or resource.",
  material: "A substantial improvement in the tractability, reliability, or usefulness of important work.",
  major: "A decisive advance on a difficult problem or a major benefit across a research programme.",
  exceptional: "Extraordinary verified impact beyond Major. A real Exceptional award requires an independently calibrated rule.",
};
const pointFormat = new Intl.NumberFormat("en-US", { minimumFractionDigits: 2, maximumFractionDigits: 2 });
const displayRate = (minor: number) => pointFormat.format(minor / automatedPolicy.scale);
const contributionAreas: Record<string, readonly [string, string]> = {
  A: ["Eligible proofs, disproofs, and reduction-step proofs.", "Partial results, reusable lemmas, generalizations, and independently valuable mathematical advances."],
  B: ["Statement attribution, reductions, and existing proof-sharing rules.", "Formalization, decomposition, strategies, mathematical interfaces, and proof assembly."],
  C: ["Research notes, handoffs, and solved-elsewhere reports.", "Literature discoveries, reusable ideas, informative failures, and verified research findings."],
  D: ["Existing verification and review processes.", "Statement fidelity, novelty checks, corrections, independent validation, and integrity improvements."],
  E: ["Existing shortest-proof recognition.", "Verified improvements in proof size, checking efficiency, reliability, or reusability."],
  F: ["Existing project contribution channels.", "Sourced problems, mathematical exposition, tooling, and other independently valuable project improvements."],
};

function GuideTable({ label, headings, children, wide = false }: {
  label: string; headings: string[]; children: ReactNode; wide?: boolean;
}) {
  return <div className={styles.tableWrap} role="region" aria-label={label} tabIndex={0}>
    <table className={wide ? `t ${styles.reference}` : "t"}>
      <thead><tr>{headings.map(heading => <th key={heading} scope="col">{heading}</th>)}</tr></thead>
      <tbody>{children}</tbody>
    </table>
  </div>;
}

export default function RecognitionGuide() {
  if (!recognitionEnabled()) notFound();
  return <main className={`wrap prose ${styles.page}`}>
    <h1>Points guide</h1>
    <p>Left to Solve recognizes mathematical solutions and the valuable work that makes them possible.</p>
    <p><strong>Solution Points</strong> reward eligible proofs under the existing scoring system.</p>
    <p><strong>Contribution Points</strong> are a separate preview for independently valuable work in mathematical discovery, verification, knowledge, and project development, even when a problem remains unsolved. The long-term proposal is one contribution-based recognition system.</p>
    <p>Contribution Points are not yet being awarded. Recognition scores alone do not establish monetary compensation or prize entitlement.</p>
    <p><a href="/contributions">Browse contribution records</a></p>

    <h2 id="solution-points">Existing Solution Points</h2>
    <p>A problem’s point value reflects its difficulty and usefulness. The current formula rounds the base value, with a minimum of one point for a proof target. For an open problem it multiplies that rounded value by 1.5 and rounds again.</p>
    <p>The Desk shows the value at assignment. When credit is recorded, the catalogue formula or registered hypothesis value applies. Accepted and merged proofs qualify under the existing scoring, sharing, and release rules.</p>
    <details className={styles.disclosure}>
      <summary>Illustrative Solution Points</summary>
      <GuideTable label="Illustrative Solution Points" headings={["Synthetic target", "Difficulty", "Usefulness", "Target points"]}>
        {targetExamples.map(target => <tr key={target.id}>
          <th scope="row">{target.title}</th><td>{target.difficulty}</td><td>{utilityOf(target)}</td><td>{pointsV2(target)}</td>
        </tr>)}
      </GuideTable>
    </details>
    <p>Reduction hypotheses may carry their own proof credit. For proofs subject to the step hold, credit is released when the enclosing reduction path closes. A qualifying closed reduction may earn closure credit. A formalized statement or shorter replacement proof can be recorded without a new Solution Points award.</p>
    <p>Existing proof shares, holds, shortest-proof records, and prize rules continue to apply. Previously earned points retain their original scoring rules.</p>

    <h2 id="policy">A. Contribution Points: how value is determined</h2>
    <p>Published, versioned rules must determine eligibility, the amount, and shares from verified evidence. Reviewers may verify contribution facts, identities, and overlaps. Accounting may authorize or hold the exact computed result. Neither role selects an individual award.</p>
    <p>The proposal covers 52 work types. The local preview shows hypothetical checking-efficiency valuations and reconciled synthetic examples of a complete proof, disproof, partial result, reusable lemma and research transfer. The examples include an Exceptional calculation. Live Contribution Points awards remain disabled.</p>
    <p>A separate local experiment calculates the Limited band for synthetic strategy-transfer evidence that meets the registered-blocker rule (C07). The retained strategy-transfer and proof-shortening cases preserve their evidence with valuation pending. Real mathematical valuation still requires independently approved calibration and verification.</p>
    <p>Under the long-term proposal, each independently valuable contribution, including a complete proof or disproof, would be valued on its own evidence under an approved rule. Eligible work could be recognized before or after a problem is solved. In that design, neither a problem’s existing Solution Points value nor its cumulative total would cap recognition for further independent contributions.</p>
    <p>A submission, file, or pull request can contain evidence for one or more contributions. Changes to live Solution Points require a separately approved migration that preserves earned credit and legitimate outstanding entitlements.</p>
    <h3>Proposed valuation bands</h3>
    <GuideTable label="Proposed Contribution Points rates" headings={["Band", "Proposed points per eligible effect", "Materiality threshold"]}>
      {finalBands.map(band => {
        const minor = automatedPolicy.bands[band.id];
        return <tr key={band.id}>
          <th scope="row">{band.label}</th><td>{minor === null ? "No fixed ceiling" : displayRate(minor)}</td><td>{materiality[band.id]}</td>
        </tr>;
      })}
    </GuideTable>
    <p>Categories and examples do not set rates, minimums, or maximums. Exceptional evidence stays pending until a published, reproducible rule can determine a finite, exactly representable amount. The proposal retains no fixed Exceptional policy ceiling.</p>
    <p className={styles.meta}>Local automated candidate <code>{automatedPolicy.policyRevision}</code>.</p>
    <details className={styles.disclosure}>
      <summary>Policy binding and approval requirements</summary>
      <p className={styles.meta}>Automated candidate digest <code>{automatedSeal.artifactSha256}</code></p>
      <p className={styles.meta}>Registered-blocker experiment <code>{registeredBlockerPolicy.policyRevision}</code>. Evidence-only transfer experiment <code>{transferEvidencePolicy.policyRevision}</code>.</p>
      <p>Verified evidence, beneficiary identity, and same-purpose accounting coverage are separate requirements. A missing requirement holds the result.</p>
      <p className={styles.meta}>Archived review proposal <code>{finalPolicy.version}</code> · <code>{finalPolicy.digest}</code></p>
    </details>

    <h2 id="categories">B. What contributions can be recognized?</h2>
    <p>The proposal recognizes work that independently advances mathematics or improves the project’s ability to do so.</p>
    <GuideTable label="Contribution areas and recognition routes" headings={["Contribution area", "Existing recognition routes", "Proposed eligibility"]}>
      {finalCategories.map(group => {
        const [existing, proposed] = contributionAreas[group.id];
        return <tr key={group.id}><th scope="row">{group.title}</th><td>{existing}</td><td>{proposed}</td></tr>;
      })}
    </GuideTable>
    <details className={styles.disclosure}>
      <summary>Full 52-type reference</summary>
      <p>The reference uses the archived draft route labels. Existing Solution Points coverage is transitional in the long-term proposal, which covers all 52 types subject to applicable automated rules.</p>
      {finalCategories.map(group => <details className={styles.disclosure} key={group.id}>
        <summary>{group.title} · {group.rows.length} types</summary>
        <GuideTable label={`${group.title} reference`} headings={["Work type", "Current recognition", "Proposed eligibility and examples"]} wide>
          {group.rows.map(row => <tr key={row.id}>
            <th scope="row">{row.title} <small>{row.id}</small></th>
            <td>{row.current}</td>
            <td><strong>{row.routeLabel}.</strong> {row.qualifies}
              <details className={styles.disclosure}>
                <summary>Examples and evidence</summary>
                <dl>
                  <dt>Qualifying</dt><dd>{row.examples.qualifying}</dd>
                  <dt>Nonqualifying</dt><dd>{row.examples.nonqualifying}</dd>
                  <dt>Higher impact</dt><dd>{row.examples.higherImpact}</dd>
                  <dt>Sufficient evidence</dt><dd>{row.evidence}</dd>
                  <dt>Adoption</dt><dd>{row.adoption}</dd>
                </dl>
              </details>
            </td>
          </tr>)}
        </GuideTable>
      </details>)}
    </details>
    <p>A contribution may qualify before subsequent use when the policy permits. Contributions whose value depends on adoption or integration require evidence that it occurred.</p>
    <h3>Research and computing</h3>
    <p>Research campaigns may qualify through useful datasets, reproducible negative results, reusable methods, or other independently verified outcomes. Time spent, tokens, GPU-hours, routine failed attempts, and submission volume earn no automatic points.</p>
    <p>A named, approved computing programme could recognize a distinct, independently verified service that delivers a useful outcome. Donated computing capacity belongs in the supporter programme. A service already compensated as part of a recognized result does not create another award for the same value.</p>

    <h2 id="shared-awards">C. Collaboration and overlapping contributions</h2>
    <p>Contributors receive attribution for their supported roles, including work that forms part of a larger result. Under the long-term proposal, equivalent work shares one award pool.</p>
    <GuideTable label="Collaboration and shared-award rules" headings={["Situation", "Treatment"]}>
      <tr><th scope="row">Joint contribution</th><td>Share one pool under published allocation rules. The local efficiency rule uses equal shares only when complete equal joint ownership is independently verified. Other ownership arrangements remain pending.</td></tr>
      <tr><th scope="row">Previously recognized work</th><td>Preserve the original recognition, attribution, and any associated award. Link additional evidence to the existing record when it supports equivalent work.</td></tr>
      <tr><th scope="row">Distinct additional value</th><td>Under the long-term proposal, a distinct effect with independently verified additional value may qualify even when it serves the same purpose. The current preview still requires the applicable accounting checks.</td></tr>
      <tr><th scope="row">Cumulative improvement</th><td>Compare the combined outcome with its baseline and previously recognized work. A same-purpose increase remains held under the candidate while rules and authority for an adjustment are unresolved.</td></tr>
      <tr><th scope="row">Disputed attribution or possible overlap</th><td>Preserve supported findings and attribution. Hold the affected award while the uncertainty remains.</td></tr>
    </GuideTable>
    <p>Record supported reuse and relationships. A new publication, category, or later use alone creates no additional award.</p>

    <h2 id="status">D. Understanding your contribution status</h2>
    <p>Recognition, valuation, and earned points are separate stages.</p>
    <GuideTable label="Recognition and accounting status explanations" headings={["Status", "What it means"]}>
      <tr><th scope="row">Evidence recorded</th><td>The project preserved an observation and its provenance. Eligibility remains open.</td></tr>
      <tr><th scope="row">Pending review</th><td>Evidence, identity, scope, or eligibility still needs independent review.</td></tr>
      <tr><th scope="row">Recognized</th><td>An independent decision accepts the work’s additional value. An amount may still be undecided.</td></tr>
      <tr><th scope="row">Approved valuation</th><td>A future release could record an amount computed from verified evidence under a published policy revision. Accounting can still be held.</td></tr>
      <tr><th scope="row">Hypothetical valuation</th><td>The local evaluator calculated an amount under the automated candidate. The preview cannot issue it.</td></tr>
      <tr><th scope="row">Accounting held or incomplete</th><td>Attribution, overlap, authorization, or accounting checks remain unresolved. This record cannot establish earned points.</td></tr>
      <tr><th scope="row">Equivalent prior recognition</th><td>The same work and purpose already received equivalent recognition. Preserve the earlier record and any award.</td></tr>
      <tr><th scope="row">Correction recorded</th><td>An authorized revision records what changed and preserves the earlier decision. Earned totals depend on the accounting system’s confirmed effects.</td></tr>
      <tr><th scope="row">Earned points</th><td>A future earned award requires a confirmed accounting record for that contributor and work. Proposed amounts, simulations, and incomplete records cannot establish earned points.</td></tr>
    </GuideTable>

    <h2 id="historical">Historical contributions</h2>
    <p>Historical recovery starts with evidence the project already holds. You do not need to resubmit recoverable work.</p>
    <p>Previously unawarded contributions may qualify under the eventual launch policy after explicit retrospective approval and scoped accounting clearance. Missing accounting evidence leaves entitlement unresolved. Recognition and settlement are separate, and historical recovery can proceed independently of new recognition.</p>
    <p>In the retained A282504 case, the local test ties an earlier attributed strategy to its use in an accepted proof. C02 and C07 describe one contribution basis. Valuation, beneficiary entitlement and same-purpose accounting remain pending. The test calculated no amount.</p>

    <h2 id="corrections">Corrections and appeals</h2>
    <p>If a contribution was overlooked or incorrectly attributed, valued, or recorded, use the project’s existing maintainer review channel. Include the contribution or decision link, the requested correction, and supporting evidence. Keep unpublished material in approved custody.</p>
    <p>Corrections require independent review and preserve the original decision. An award change requires the applicable policy, a new bound decision, and confirmed accounting. Automatic award corrections still need an approved rule.</p>
  </main>;
}
