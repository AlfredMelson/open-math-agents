# Left to Solve — Protected Legacy Compatibility (first functional integration slice)

**Frozen base:** `7b89561ebeec8b0fd1d224c8a0363128371f9de8`.
**Qualified baseline:** the exact Continuous Native Browser package, reported locally qualified with 142/142 tests, 10/10 live browser tests, PostgreSQL 16.16, and 201.30 hypothetical points. Its bytes and all earlier SQL migrations are unchanged. No actual points issued. No production authorization.

## Run on your existing Mac

Extract the zip to Downloads. From the same `open-math-agents` repository used for the previous qualification, run:

```sh
python3 ~/Downloads/lts-functional-integration-v2/run_functional.py --repo .
```

The runner verifies the new package, the pinned nested baseline, and the exact frozen Git source objects, then uses the qualified scratch-only baseline runner with additional phases. It uses existing Node 22, PostgreSQL 16, Python 3.11+, locked native dependencies, installed Playwright browsers and the existing macOS loopback sandbox. It never fetches a repository or installs dependencies, never changes the original checkout, and does not access a production database. The user can set `--pg-bin`, `--modules`, `--playwright-module` or `--output` as before. `--verify-only` checks package integrity and prepares/compiles the extended runner without launching anything. `--offline-only` intentionally cannot report complete qualification.

Output `functional-results-<UTC>/result.json` includes logs and qualified scope flags. Share its result summary and relevant failed log if necessary. The target is `PASS_LOCAL_PROTECTED_LEGACY_COMPATIBILITY`, **189 tests (142 inherited + 41 new offline + 6 new PostgreSQL)**, with zero skipped. Do not equate this with `PASS_LOCAL_COMPLETE_RECOGNITION`.

## V2 correction following the local PostgreSQL run

V1 passed 178 of 179 executed tests; its live browser phase did not run. The protected-release concurrency case reached the original 029 projector, but its test incorrectly supplied a batch size of 500. The frozen `contribution_points_v1.project_shadow(text,integer)` permits 1–64, unlike the automated projection's limit of 500. V2 changes only the test: it expects the oversized call to fail without changing the outbox, calls the frozen projector with 64, requires all five pending events to project in order, and checks exact replay, receipt count and a drained outbox before the original independent allocation reconciliation. All six PostgreSQL test cases and their original checks remain. No migration, implementation, permission, valuation rule or production control changed. The 189-test target and success label are unchanged. V2's actual PostgreSQL and browser qualification still needs to run on the Mac.

## Additions

### Optional migration 053 — protected 029 obligations

Install after 051 in a fresh private shadow database before any recognition cut. This is the original 029 *Contribution Points shadow rehearsal writer*, not the deployed Solution Points service. The bridge requires a complete census of already prepared legacy pools, exact original event/entitlement bytes, independent scope/effect/unit mapping, and an authenticated pre-cut admission ordinal as custody input. It retains the original award and beneficiaries, never creates a new legacy award, and maintains separate legacy and new recognition balances. Any unprepared pool, missing coverage, unresolved mapping or unsupported adjustment blocks the transition. The mapping is a trusted synthetic custody input; it is not proof of mathematical equivalence or actual historical production obligations.

A sealed release command can be executed only through the dedicated non-login role and wrapper, using the original 029 state machine and its existing clearance and authorization. It is rejected while a recognition cut is unavailable or withdrawn, while the journal is paused or quarantined, or when the exact original terms differ. Old sources are pinned; the only supported change is an exact once-only release suffix plus corresponding outbox entry. All mapped work/effect/comparison units remain reserved even if the old obligation is unpaid. New 029 captures, pools, decisions and adjustments remain fenced after activation. Initial 029 preparation is possible only in a fresh disposable lab before any unified or expansion cut or valuation exists. The qualified automated movement dispatch stays in place. The shared transaction/custody locks are reused; no added infrastructure, new award writer or synchronous checker work.

The independent `legacy_bridge.py` census compiler and replay check exact prefix/suffix, original amounts and allocations, outbox, projection and cross-ledger overlaps. The new PostgreSQL suite checks: (1) three protected legacy pools (0.50 already released, 2.00 approved outstanding, 2.00 still outstanding) with expansion successor activation, newer settlement, concurrent protected release/older settlement and exact retry; (2) omitted inventory and wrong cutoff rejected; (3) wrong role, altered command, new legacy capture and rollback; (4) withdrawal and checkpoint commitment; (5) prior legacy overlap withheld using actual processor-derived candidate; (6) full previously qualified 52-movement mixed reader scenario with migration 053 installed and no legacy inventory. The sixth test preserves automated writer behavior, not a simultaneous all-family legacy trial. The local browser regression remains the original qualified 052 scenario, not a browser presentation of legacy obligations.

Expected final first-scenario separate totals: 2.50 released legacy shadow points, 2.00 protected outstanding legacy shadow points, and 6.00 new shadow recognition points. Neither balance is earned. These database results are **not yet measured**.

### Retained admission evidence adapters

`lib/recognition/expansion/admission-adapters.mjs` adapts independently authenticated retained inputs into the existing submission priority receipt body. The site receipt hash-chain field order comes from frozen `lib/submitcore.ts` (blob `f43f419bbdd2e8afb80e564705a682e10508fc46`); it checks exact artifact SHA-256 and Git blob, independently pinned contiguous receipt endpoints, and live signed-manifest custody. A PR or registered branch needs an authenticated exact-version event, or a conservative observed absence/presence interval with exact retained revision membership and bytes. Ordinary/batch checking use the same ingress. Identity at admission, source/canonical claim binding, and independently bounded clock offset/uncertainty are required. No PR creation date, commit-author date, checker completion date or merge date can substitute for exact version admission. Uncertain intervals and earlier unresolved equivalent submissions remain held by the existing priority resolver. The signer is separate from the adapter. This is **not** a live GitHub/site/branch collector or an authenticated production membership export. Its synthetic provider witnesses do not establish real production admission history.

### First-correction nonposting reference

`lib/recognition/expansion/correction-reference.mjs` re-evaluates an exact original booked expansion candidate and independently signed original head, then computes first-correction deltas from verified replacement evidence under the original policy, scope, submitted artifact, and event ordinal. It handles ownership changes and reductions from a verified subset of previously recognized units, or a zero reversal from exact independently attested invalidity. Original compensation reservations remain protected after either reduction or reversal. No discretionary amount input, new value or stale head accepted. A changed scope, additional units, unverified invalidity or unapproved replacement remains held. This is a **non-posting reference** only; it has no writer authority and cannot execute an actual journal correction. General correction chains, upward revaluation, full reversals in PostgreSQL, and native correction publication remain outstanding.

## Verification in the independent workspace

All 96 available baseline offline regressions and 41 new offline checks passed (137 total, no skips): 39 unified/priority/marginal, 14 unified reference, 18 rotation reference, 17 overlap/read contract, 8 overlap reference, 15 legacy reference, 16 admission adapter, 10 correction reference. Tests use actual recovered processor code for expansion evidence; unrelated frozen dependencies are fail-on-use sentinels. Source signatures and Python syntax/runner anchors reviewed. The new 053 SQL is **unexecuted** here: PostgreSQL 16, full frozen checkout and macOS native runtime are unavailable. The six new PostgreSQL cases and full 142 inherited actual native qualification must run on the Mac. No claim that the 189-test target has passed. The pinned earlier 142-test result is user-reported, not independently rerun on this host.

## Explicit scope limits

- This compatibility slice does not implement unrestricted successor cut rotation for every incumbent family; overlapping originals still use the qualified expansion scope. It does protect mapped legacy obligations and reserves against all families in the opening and successor cuts.
- It does not permit arbitrary legacy awards, adjusted legacy obligations, deployed SQL/KV/helper/batch/direct writers, or uncontrolled cross-ledger settlement. Effective production routes and common-cut custody require separate owner evidence and authority.
- Production admission feeds, provider completeness, verified exact-version observations, real clocks and beneficiary evidence remain unqualified. The new adapter is ready for retained authenticated inputs, not an instruction to fetch private archives or modify live submissions.
- General amount-changing correction and reversal posting, overlapping correction chains, real calibration, foreground performance/isolation, hosted deployment and production issuance remain unqualified. Existing Solution Points remain authoritative. No production access or additional expenditure.
