# Left to Solve — All-family correction preflight

**Status: local qualification candidate. First ownership-only revision, nonposting.** Exact All-Family Settlement archive retained byte-for-byte; user-reported 307/307 tests passed, including original settlement of 52 movements totaling 201.30 hypothetical points and 25 browser checks. No change to SQL, native readers, production configuration, authorizations or award balances. Existing Solution Points remain authoritative in production.

## Run on your Mac

Extract to Downloads, then execute from your same local `open-math-agents` checkout:

```sh
python3 ~/Downloads/lts-all-family-correction-preflight/run_correction_preflight.py --repo .
```

Expected final status `PASS_LOCAL_ALL_FAMILY_OWNERSHIP_PREFLIGHT`, **348 tests** (307 inherited + 21 new Node + 19 new Python + 1 new mandatory real PostgreSQL integration). The original phases are unchanged. The new PostgreSQL phase repeats the qualified original settlement scenario and adds a read-only audit at the fully settled stage. This is intentionally a separate test, not a change to the inherited test. Logs and `result.json` under `correction-preflight-results-<UTC>/`. See `ownership_preflight_postgres.log`, especially `ALL_FAMILY_CORRECTION_PREFLIGHT_OK`. The optional `--pg-bin`, `--modules`, `--playwright-module`, `--output` remain available. `--verify-only` checks integrity and compiles the nested runner, not the database. `--offline-only` cannot qualify any live gate. Use the same existing PostgreSQL 16, Node 22, Python 3.11+, macOS isolation launcher, locked dependencies and two installed browsers. No downloads or installations.

## What the preflight covers

Two independent implementations (JS preparation and Python reconciliation) compute a first ownership-only revision for each of the four award families. The signed fixture decision identifies the replacement beneficiary census, not an amount. The old economic value, rule, original policy, source, effect, units and original cut stay unchanged. Exact first-head binding and current independently retained originals are mandatory; non-original heads, competing requests for the same head, aliased or revoked signatures, unsigned changes, no-ops, duplicate owners, invalid integer allocations, altered wires, substituted reservations and overflow are rejected. The Node preparer authenticates fixture signatures using pinned keys, and Python independently rederives wire bytes, per-beneficiary allocations and deltas. The Python oracle does not independently authenticate signatures. Both receive independently retained, previously reconciled originals, rather than evaluating new mathematical truth or ownership claims. The fixture generates synthetic ownership witnesses and trusted keys only for this test; they are not production credentials or independent evidence of real ownership. All output remains `earned=false`, `postingAuthorized=false`.

At the real PostgreSQL settled stage, independently verify all 52 original valuation bytes, movement heads, authorizations, reservations, units, activity and balances. Select one original from each family for a synthetic reassignment to two unused fixture beneficiaries. Recompute final heads from scratch as well as applying deltas. Require 4 prepared corrections, 48 unchanged original works, 201.30 hypothetical points conserved, zero correction postings, identical strict journal digest, unchanged exported rows and unchanged separately protected legacy audit. In the actual database, the 52 original movements remain the only recognition movements. The existing original withdrawal regression runs afterward. No new SQL or additional write paths are invoked by the correction preflight.

## Critical E01 result: invalidity is not merely an isolated reversal

Under the existing fixture, the original anchor is 1000 normalized characters; measured candidates in admitted order are 800, 900, 800 and 600. The calibrated cumulative value yields `[300, 0, 0, 700]` minor points. As a *counterfactual* (not a finding of actual invalidity), exclude the first measurement and replay every later measurement under the original policy, including the zero-increment rows:

| Admitted candidate | Original award | Counterfactual award |
|---|---:|---:|
| 800 characters (excluded) | 3.00 | 0.00 |
| 900 characters | 0.00 | 0.50 |
| 800 characters | 0.00 | 2.50 |
| 600 characters | 7.00 | 7.00 |
| Total | 10.00 | 10.00 |

An isolated 3.00 reversal would under-recognize the remaining verified history by 3.00. There are also changes to the earlier low-water intervals; original permanent reservations must not be deleted or silently released. The simulation also tests excluding the last measurement (remaining value 3.00) and excluding all four measurements (remaining value zero). It produces `HELD_REQUIRES_ATOMIC_E01_SCOPE_REPLAY` and no executable valuation or reservation changes. It assumes the retained verified measurements, chronology, original anchor and policy are unchanged and only the specified candidates are counterfactually excluded. A real semantic invalidation could affect other dependencies or the baseline; no real invalidity has been established.

## Remaining engineering gates

1. First ownership-only revision writer: implement role-separated durable custody and independently verified ownership, atomic latest-head comparison and unique predecessor reservation in the existing journal transaction; independently reconstruct exact valuation bytes and family-specific entitlement IDs; preserve all permanent reservations and existing authorizations. One existing signed journal, never a parallel balance ledger. Test replay, concurrent competing decisions, failed transaction rollback, expired/revoked authorization, overlapping cuts, crash recovery, outbox/projection, checkpoint and original legacy obligations. The preflight does not create this writer.
2. Mathematical and E02 amount/reversal semantics: re-evaluate the exact original admission with independently authenticated replacement or invalidity evidence under the original rule. Corrections can only reconcile the originally compensated effect; separately valuable new effects require their own admission. Do not equate signed synthetic claims with mathematical truth, benchmark validity or contributor ownership.
3. E01 economic corrections: authenticate complete affected low-water scope, including zero-value records, persistent opening frontier, chronology and dependencies; calculate exact before/after distribution. Design an atomic journal batch covering all affected positive, zero-to-positive and revised records. Preserve an append-only reservation history and prevent old invalidated intervals from being claimed twice. Lock scope and every affected head consistently; verify full conservation, concurrency with new admissions, interrupted retries and atomic projection/publication. Do not remove any existing rotation or posting fence to pass qualification.
4. Extend native read/projection history to the other families and qualify actual Chromium/WebKit behavior. Complete unrestricted cross-family successor admission, concurrent legacy-writer exclusivity, real evidence and production performance (AC-02) before any deployment or award issuance. A successful preflight remains **not** all-family correction writer qualification, E01 atomic economic replay qualification, universal writer activation or production qualification.

## Evidence available in this package

21/21 Node and 19/19 Python offline tests passed in the preparation workspace (logs in `evidence/`). The workspace contains no PostgreSQL 16 server or complete native macOS browser runtime. All 307 previous results are user-reported local evidence, not newly executed here. The new mandatory actual PostgreSQL fixture is **NOT RUN** here. No actual points issued. No Codex involvement.
