# Left to Solve — 52-type native integration candidate V3 (browser harness correction)

**New candidate requirements:** submission-time priority across ingress pathways and fair marginal recognition for shorter Lean proofs. See the [submission priority and E01 technical contract](additions/docs/contribution-points/submission-priority-and-shortening.md).

**Status: browser harness corrected; full native qualification must be rerun. Not production cleared.**

### V3 correction scope

The user's V2 Mac qualification reported eight software/database phases passing (397 tests), including the mixed PostgreSQL phase, and one of four native browser cases passing. The two traversal cases asserted against frozen mathematical detail pages before `CurrentCut` had confirmed publication; withdrawal failed because `/bin/ps` was denied inside the browser sandbox. Disabled mode passed. The full Mac logs were not supplied here. The exact V2 test source and frozen `CurrentCut` support these diagnoses.

V3 changes only the qualification runner and browser harness, with new helper/test files. Every other V2 manifest entry is unchanged except this README. All scoring, journal, native read-model, SQL migrations 046–048, launcher edits and sandbox policy remain unchanged.

- Every paginated catalogue and valued detail page now waits for a visible, confirmed publication state before asserting values. Hidden server-rendered text never satisfies the check. A withheld or stalled page fails; only an observed successful cut rollover permits one fresh detail navigation. Existing stale-cursor restart remains bounded.
- The outer Python runner, outside the browser sandbox, validates the publisher as its own enabled launcher's live direct child in its private process group with exact local review-service arguments. A single private scratch-file request triggers the existing SIGUSR1 withdrawal signal. The browser receives an atomic acknowledgement after the signal, verifies pre-withdrawal availability, observes 503, and requires terminal withheld states after history restoration and fresh navigation. The original loopback sandbox is unchanged. The withdrawal test no longer relies on a sample set by another browser case.
- Local controller tests: 15/15 passed (14 unit cases plus a real signal to a disposable dummy child). Visibility helper: 7/7 passed in Chromium on in-memory HTML fixtures using explicit navigation/API adapters. An initial direct-loopback fixture attempt was denied by the local Chromium administrator policy; it is retained as a blocked-attempt log. Neither the synthetic browser tests nor the dummy child qualifies the actual native application. WebKit, macOS sandbox behavior, and the full V3 run remain unexecuted here.

The full runner retains the original nine phases and requires all four actual browser tests to pass, with no skips. With unchanged test counts, the expected full result is 397 software/database + 4 browser = 401 tests. The 22 new harness checks are separate local evidence and are not added to that total.

Base: `7b89561ebeec8b0fd1d224c8a0363128371f9de8`.
The included v2 qualification patch is unchanged. In the previous user-reported Mac run on PostgreSQL 16.16 it passed 243 Node, 21 independent reference and 12 PostgreSQL tests. Migration 046 is byte-for-byte identical to that candidate (`ee737d9ef5fd47e3d26713f20eb8ed52f954fbf5de63ed081520bbf9d818ff6f`). This package adds two shadow-only migrations and tightly scoped native/read/reconciliation extensions. It does not publish to GitHub or change your original checkout.

## Run the complete local qualification

Extract the zip into Downloads and open Terminal in the existing `open-math-agents` repository (the same location used for qualification v2).

```sh
python3 ~/Downloads/lts-native-integration-v3/run_native.py --repo .
```

Requirements: existing local Git objects for the frozen revision, Node 22 with `node:sqlite`, Python 3.11+, PostgreSQL 16, macOS `sandbox-exec`, existing locked application dependencies, installed Playwright Chromium and WebKit. No installation, fetching, production connection or new infrastructure is performed by this runner. The original repository is read only; a temporary local Git commit in a private scratch tree permits the original native launcher to archive the exact candidate. Existing installed modules are reused, not modified. The frozen launcher creates private Unix-socket PostgreSQL and loopback-only services.

If the prerequisites are installed outside the standard checkout, supply their paths:

```sh
python3 ~/Downloads/lts-native-integration-v3/run_native.py --repo . \
  --pg-bin /opt/homebrew/opt/postgresql@16/bin \
  --modules /path/to/existing/node_modules
```

Use `--playwright-module /path/to/playwright/index.mjs` if Playwright is installed separately. Existing `CPV1_PG_BINDIR`, `LTS_REVIEW_MODULES`, and `PLAYWRIGHT_MODULE` also work. The runner refuses missing source objects, ambiguous edits, modified migration 046, skipped tests, missing runtime or missing dependency paths. `--database-only` stops after local database tests and reports browser qualification NOT_RUN (exit 2, not a full pass). `--offline-only` stops before database and browser tests. `--preview` launches the actual enabled native application only and prints the loopback URL; Ctrl-C stops the private services. Preview mode is not full qualification.

## Expected integrated fixture, not a measured PostgreSQL result

| Scope | Original movements | Hypothetical points |
|---|---:|---:|
| Frozen E02 and mathematical routes | 6 | 59.30 |
| 45 expansion categories | 45 | 135.00 |
| Combined | 51 | 194.30 |

Two synthetic contributors should receive 97.15 hypothetical points each. Earned points must be zero. The catalogue should contain 53 records: 51 recognized, plus the frozen held and pending records. Fifty category IDs have a direct recognized example; the full 52-type guide includes A06 and C02, which share the partial-result and transfer families. Do not book a second award for a shared effect.

The native fixture now derives the 45 prospective synthetic scoring ordinals from authenticated admission instead of verification time; E01 measures actual synthetic proof bytes using the frozen Lean counter (1118 to 878 characters), and the independent reference cross-checks the exact outcome and 3.00 compatible amount. The new marginal E01 formula is non-posting and unadopted. This does not yet enforce real submission priority across all writers or change existing Solution Points.

The mixed PostgreSQL test checks actual journal and outbox counts, both beneficiary totals, 53-record pagination, all 45 new details, policy sets, exact valuation/target/category binding, renewal and withdrawal. Native browser tests traverse all 45 new details and the frozen mathematical and efficiency records, including the 27.30-point hypothetical Exceptional example, narrow viewport, scoped overlays, disabled routes, and withdrawal.

## Scope and safeguards

- 047 registers the sealed expansion rules in the existing shadow publication-policy catalogue. 048 extends the existing native record staging and bounded read functions. No production migration is proposed or executed by the runner.
- The original publication and independent reconciler are extended, not replaced. The initial frozen fixture journal is independently reconciled; its exact synthetic incumbent census is mapped into prior compensation before the expansion cut activates. Existing 046's incumbent writer fence remains active thereafter. This qualifies combined records and sequential coexistence only, **not concurrent mixed-family writes or universal cross-family semantic equivalence**.
- New native response v3 carries exact mixed policy references. Frozen v1/v2 remain supported. All expansion valuations are synthetic and non-issuing. The server verifies exact journal membership and latest movement; the native model rejects unknown route/category/revision, nonconserved amounts and earned claims. No sensitive receipt bytes are published.
- The local native candidate uses synthetic custody and rates. There are no real calibrated awards. All original AC-01–AC-12 limits remain in force; AC-02 is still failed. Existing Solution Points remain authoritative. No archive access, historical evaluation, infrastructure changes, additional expenditure, live database use or PR creation.
- This environment did not contain PostgreSQL 16 or the complete native checkout. The four offline suites ran against the recovered, hash-verified relevant frozen files and actual expansion implementation, with fail-on-use sentinels for unrelated frozen dependencies. Source transforms for the remaining exact blobs are checked on your Mac by the runner. The admission and shortening candidate modules, actual modified expansion fixture and independent publication input verification executed here. New migrations, mixed PostgreSQL fixture, full application build and browser tests have not executed here. The user subsequently reported all eight V2 software/database phases passed locally; only the V2 browser phase failed. The provided results are not a hosted or production qualification.

## Locally executed evidence in this package

243 JavaScript, 21 original independent reference, 72 native read-contract, 30 submission-priority/shortening and 11 mixed reference checks = **377 passing offline checks**. The mixed reference includes actual expansion processor receipts plus a reference incumbent export, not a SQL execution. An isolated TypeScript check of the modified read model passed. Python and browser-test syntax checks passed. The user also reports the V2 native run passed all 397 software/database tests. Rerun those phases and the corrected four-case browser suite; the V3 harness evidence above is separate.

The runner stores separate logs and `result.json` in `native-results-<UTC timestamp>` alongside itself. Exit 0 in the default qualification mode requires all nine suites to pass with no skips. It reports `PASS_LOCAL_FENCED_NATIVE`, never production readiness. On a failure, share `result.json` and the relevant log(s). The runner's private database and app scratch are cleaned on normal completion, with cleanup errors reported rather than silently deleting a live cluster.
