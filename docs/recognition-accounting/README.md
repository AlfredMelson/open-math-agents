# Local accounting and publication review

This review slice starts from PR1’s sealed E02 evaluator. It takes exact valuation JSON bytes and their SHA-256 from the trusted local scoring process. The shadow writer accepts a separate, digest-bound accounting receipt and records a hypothetical movement only after the scope, lineage, overlap and custody checks pass. The independent Python reconciler verifies raw authorized movements and their projected activity before the database flips the published pointer. An indexed, read-only role serves the resulting bounded pages. Every returned movement or page remains hypothetical with `earned: false`.

## Review and reproduction

Set `CPV1_PG_BINDIR` to the `bin` directory of an installed PostgreSQL 16 distribution. From this checkout run:

```sh
python3 -B tests/test_recognition_accounting_shadow.py -v
```

The tests require Python 3 and Node. They run the existing evaluator with synthetic evidence signed by distinct ephemeral Ed25519 keys, then use six fresh private PostgreSQL clusters. PostgreSQL listens on a Unix socket inside mode-0700 scratch. The launcher installs SQL only in `contribution_points_v1_shadow`, requires a shadow session for writer calls, and leaves 029’s separate write mode disabled. It creates no remote connection or production credential.

The disposable integration is callable from `scripts/recognition-accounting/shadow_publication.py`. Use `ShadowDatabase(binary_path, private_scratch).running()`, then `ShadowPublication(db, manifest_digest, actor_ids)`. Start with externally authenticated receipts and supply their exact values:

1. `record_valuation(payload, result_digest, predecessor=None)` preserves the evaluator’s original JSON bytes. It checks the audience before passing bytes to `lts_automated_points_scorer`.
2. `authorize(event, result_digest, coverage, overlap, expires_at, predecessor=None, evidence_digest=receipt_digest)` records independent accounting evidence as `lts_automated_points_accounting`. Positive and held authorizations are explicit.
3. `apply(event)` uses `lts_automated_points_runner`. Pending accounting and equivalent 029 credit stay out of the movement journal. The custodian’s pause, revocation and expiry check guard actual movement insertion. Corrections cite the previous movement and leave its original valuation and policy intact.
4. `project(limit=500)` applies outbox movements with a transactional checkpoint under `lts_recognition_projector`. `renew()` runs a membership census under the reconciliation role, prepares a cut under the builder, independently recomputes membership and activity receipts, and asks the publisher to expose the complete cut for 120 seconds. Unprojected movements leave the prior complete cut visible until its lease expires. Timing out or refusing a renewal creates no new publication.
5. `read("leaderboard", (epoch, generation, after_minor, after_id, limit))` and `read("beneficiary_profile", (actor, epoch, generation, before_sequence, limit))` use the reader role and epoch-bound indexed keysets. Pass `None` for unused cursors, and use only the authorized review audience for profile queries. `withdraw()` raises the epoch floor and clears the pointer. To stop the sandbox, close its context and remove the disposable scratch directory.

The six regression tests cover signed 3.00 and 20.00 valuations with independent complete and incomplete accounting, replay and old-cursor rejection, same-policy append-only correction distributing 10.00 across three beneficiaries, denial of cross-role and mismatched amount/lineage calls, competing-valuation hold, concurrent exact replay, matching 029-pool exclusion, expiry while waiting for the custodian lock, and withdrawal after a simulated gap in authoritative outbox membership. PostgreSQL tests the actual role and procedure boundaries. The test scorer uses trusted fixtures to exercise one eligible lane, while classifications with no scoring rule remain outside the journal.

## Source custody and remaining boundaries

- SQL 029 is the exact frozen RC1 shadow source, SHA-256 `0cf6cb4bf13453a32d3c928d423c5801ce89d4741e99bf799142467aae903db9`. SQL 030–034 and the independent replay scripts are byte-identical to frozen candidate `c5c1fc2803e9636e3bd7be0358addd3fb5dceee6`. SQL 035 only hardens the movement insert’s expiry check after the shared custody lock. The launcher runs a full census on every local renewal. Hosted reconciliation needs a separately qualified cadence and monitored source-integrity coverage at deployment scale.
- The SQL scorer role is a trusted service boundary. It validates result bytes, normalized shape, registered rate and allocations. The evaluator authenticates the evidence and derives the band, and the independent reconciler derives balances from the journal. Deploying a scorer identity and binding its authenticated result to a protected write capability remain production prerequisites. Direct write access by reviewers or administrators belongs outside the application trust model.
- Freeze evidence is preserved even when assessments conflict. Competing valuations for the same work, purpose and predecessor fail closed. Resolving those holds still requires a general append-only supersession policy and its authority model.
- The overlap lock covers the paired disposable 029/030 journals. Production SQL, KV, helper, recovery and manual accounting routes require exclusive authorized ownership and explicit historical equivalence reconciliation. This review offers no historical opening balance, recognized entitlement, actual settlement, or live leaderboard.
- The local Unix socket cluster trusts its owner, and the out-of-database epoch floor is stored on the same laptop. Hosted isolation between credentials, custody, backups, restore, monitoring and cache withdrawal remain separate operational qualifications. Both the scorer output and accounting clearance in these tests are synthetic.
