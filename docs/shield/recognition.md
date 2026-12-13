# Submission order, recognition and appeals

**Disabled review candidate.** A receipt establishes admission of a specific package. It does not award credit. The verifier may continue checking later work during a dispute. A publication approval allows disclosure of an exact package. It grants no authority to settle a balance. Existing Solution Points, earned recognition and outstanding obligations remain in place.

## What happens when checks finish out of order

For two filings on the same target, the earlier authenticated, eligible filing keeps its place even if the second finishes checking first. Changes to the file get their own revision. A prior unresolved filing keeps competing recognition provisional. Separate mathematical effects can be considered independently. A reduction, a proof, a shorter proof, a formalization and individual contributions within a collaboration can require distinct judgments. Neither file similarity nor a timestamp establishes authorship or intent.

[The operator view](../../tools/shield/priority.mjs) shows sequence and pending reviews for one scope. It retains the widest supported interval for a rival and checks that all observations have a common time, including observations in older signed snapshots. It flags omissions, conflicts and possible ties. Review age runs from admission for every unresolved item. The view lacks the independent source comparison required for adjudication. It cannot authorize settlement.

## Where a hold applies

With neither binding nor reserved list installed, existing site behavior continues. A partial installation must fail closed. An active reservation covers the entire reduction tree, including sibling steps that can release a parent obligation. A similarly named unrelated problem is separate. Reservations must survive suspension, catalogue rotation, rollback and old receipts. Preserve them until an independently authorized reconciliation. This candidate has no automatic unhold command.

| Path | Enforcement in this candidate | Remaining authority |
| --- | --- | --- |
| Public PRs, intentional collaboration, registered branches, batch members and administrative replays | The [verdict route](../../app/api/verdict/route.ts) checks trusted PR or receipt context and reserves affected members before a contributor verdict, team share, formalization, shorter-proof event or reduction registration. A held request receives a retryable failure. | Repository merge and attribution, trusted source snapshots and complete per-member history. A public branch may already have disclosed work. |
| Credit retries, workflow and ledger batches | The [ledger route](../../app/api/ledger/route.ts) requires a durable hold for every reserved entry before acknowledging a mixed batch. Malformed members keep the batch retryable. A PR already held cannot be cleared under a different path by replay. | The client advances one cursor. A held acknowledgement means custody for review, never a credit. KV and database reconciliation remain separate. |
| Landed site submissions | [The queue store](../../lib/submitstore.ts) uses committed receipt paths when recording credit responses. A reserved unresolved credit stays owed for retry. A previously recorded success stays intact. | The site sequence identifies the exact receipt within that site. It cannot order a PR or protected admission on a different clock. |
| Protected submissions and releases | Authenticated openings, attempts and current verification evidence feed offline review. Confidential proposals without a known target stay outside automatic comparison. | Independent source reviewers must check the actual opening, dependencies, hypotheses, authorship and attribution. |
| Direct database writers, backfills, compensation and manual corrections | Isolated rehearsal only. No accounting credentials or write path are provided. | Keep these writers frozen for affected scopes until each owner verifies equivalent controls, replay and reconciliation. |

The [site adapter](../../lib/shield.ts) requests a fresh acknowledgement over a private binding for every participating write while reservations are active. The [host](../../tools/shield/host.mjs) checks the catalogue, prior admissions and durable reservations. It commits held evidence before acknowledging. Failure or disagreement keeps the writer waiting. The gateway must authenticate the site service and keep this path private. A nonce ties a reply to a request. Service authentication remains essential.

### Writer inventory for deployment review

Trace the deployed versions of `verdict.yml`, `backlog.yml` and `batch-pr.yml` through `tools/credit.sh`, `ledger_entry.py`, `ledger_post.sh`, `batch_pr.sh`, `site_batch.sh`, `credit_retries.py`, `credit_backfill.py` and `writer_credit.py`. Check the receipt queue, `/api/verdict` and `/api/ledger` against `lib/db.ts`, `team.ts`, `deskd1.ts`, `ledger.ts` and `ledgercore.ts`. Verify existing `/api/compensation` and `lib/compensation.ts` obligations separately. Balance and display authorities can diverge.

The offline `tools/ledger_backfill.mjs` export can be imported directly into the separate Workers KV backfill family. An owner import bypasses the route. Inventory all privileged SQL and KV writers, direct D1 calls and service-role RPCs. Review Supabase migrations 001, 004 and 033 and the pending 022, 023, 027 and 028 proposals against the actual installation. The files alone cannot demonstrate which changes are deployed. Retire older writers before opening intake. Application guards alone cannot constrain direct administrative writes.

## Offline review contract

[The review adapter](../../tools/shield/recognition.mjs) accepts a separately pinned adjudicator. The caller must supply it from a trusted installation. There is no network fetch, embedded rules engine or replacement scoring scheme.

1. Work on an authenticated, isolated snapshot. Use `protectedCensus` for the selected scope. The unsigned records identify the numeric account, original receipt leaf, artifact or complete manifest, root path, target, chain and admission interval. Keep these records private. The interval must reflect clock evidence and includes at least a minute of uncertainty on each side.
2. Collect signed cumulative source snapshots for GitHub PRs, registered branches, protected filings and site receipts. A snapshot commits to complete membership through a stated time. Require the exact repository, scope, clock domain, schedule, verification contexts, active grants and an externally pinned current digest. Keep earlier revisions, unresolved members, withdrawals, provenance and distinct effects. Do not compare unrelated counters, infer admission from merge time or manufacture a record for missing history.
3. For each terminal protected verdict require a separate `comparison` signed by the active independent reviewer. Bind `id`, receipt `leaf`, the current `verification` digest and a `proof` digest for the comparison record. The verification digest binds the attempt, image and available validation evidence. Automated certificate replay alone cannot establish source fidelity. A manual exclusion cannot stand in for mathematical verification. Keep every unresolved disagreement on hold.
4. Sign `reviewCommitment` in the `priority-seal` domain. The seal covers source history, local census, appeals, legacy holds, action history, trust configuration, comparisons and registered writer keys. Pin its digest outside the store. A valid signature alone cannot establish latest state or prove an outside custodian supplied complete history.
5. Call `replayReview` with all snapshots in order. It rechecks local membership, invokes the adjudicator on each snapshot and checks continuity. It holds a changed selection, missing member, unresolved legacy reservation, stale snapshot, expired configured witness, invalid signature or open appeal. Both the latest snapshot and seal have a proposed five-minute freshness limit. Read each decision independently. A completed review can contain held effects.
6. For a synthetic exercise only, use `rehearsal()` in memory or a disposable, empty SQLite journal. Each of `verdict`, `ledger`, `team`, `site`, `batch`, `admin`, `backfill`, `correction` and `external` needs its own registered public key to acknowledge an effect. Sign `writer-intent` over `writer`, `effect`, `current` (the seal digest) and `identity` (the exact selected choice). The journal accepts one immutable choice per effect and one acknowledgement per writer. A disagreement rolls back the batch. Freshness is checked again inside the transaction before commit.

One journal fixes one seal per scope. New evidence or an independently valuable later filing requires renewed review. The rehearsal cannot advance a production journal, clear a hold, compensate a contributor or demonstrate atomicity across external services. The tests use synthetic signing keys. They qualify the protocol separately from real writer ownership and deployment.

## Historical evidence and appeals

[Historical classification](../../tools/shield/history.mjs) accepts minimized, already authenticated observations. Keep exact source reference, path member and revision separate. Queue position and recognition evidence may preserve obligations but cannot create a filing clock. A landing time may contradict a claimed interval. Only bounded evidence can advance for further adjudication. Partial or insufficient evidence preserves review. Conflicts require independent examination. Retain prior recognition in every state. Do not derive a correction, accusation or rank solely from this classifier.

Age unresolved admissions and filed appeals at 24 hours and escalate for human review. Review unresolved matters daily. Time alone never transfers priority. An intake signer records `file` against the exact revision with a private evidence digest. A separate appeal authority may `affirm` or `request_recheck`. Each signed record includes its predecessor and event time. The latter action must cite the exact prior verification. It remains held until a new independently verified lineage is available. The appeal log cannot certify its own recheck or edit a receipt. A staffed intake, escalation owner, clock policy, correction process and review deadlines require approval before use.

## Local qualification

From the repository root with Node 22.23 or compatible Node 24, run

```sh
node --experimental-strip-types --test tests/shield-routes.test.mjs tests/shield-recognition.test.mjs tests/shield.test.mjs
```

The site tests substitute local identity and writer endpoints and run the actual route handlers. The recognition unit tests use an adjudicator double to exercise the boundary. Neither suite qualifies the external source feeds, adjudicator installation, reviewer judgment, service credentials or live accounting. See the [operating guide](operations.md) for shutdown and recovery.
