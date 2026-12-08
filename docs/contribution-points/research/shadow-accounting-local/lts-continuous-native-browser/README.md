# Continuous Native Browser Qualification

**Engineering qualification only, no earned points.** Base Git revision `7b89561ebeec8b0fd1d224c8a0363128371f9de8`. The embedded `uninterrupted-v2.zip` is byte-for-byte identical to the package reported locally qualified with 110/110 tests on PostgreSQL 16.16. It remains unchanged. This package adds a private live scenario controller, native browser tests, and exact-anchor scratch-only launcher and test-fixture hooks. No SQL migration or scoring implementation is changed. No protected archive access, production deployment, paid service, new mathematical checking or Codex.

## Run the complete qualification

Extract into Downloads and, from the existing repository location:

```sh
python3 ~/Downloads/lts-continuous-native-browser/run_continuous_native.py --repo .
```

The existing macOS Python 3.11+, Node 22, PostgreSQL 16 binaries, pinned Git source, installed locked application dependencies, installed Playwright module and Chromium/WebKit browser binaries must already be present (as for your earlier successful Native V3 run). Optional flags: `--pg-bin /path/to/postgresql16/bin`, `--modules /path/to/existing/node_modules`, `--playwright-module /path/to/existing/playwright/index.mjs`, `--output /path/to/new-results`. The runner does not download or install packages, fetch remote Git objects, connect to production, or write to the original repository. It uses disposable local Unix-socket databases, loopback-only browser traffic and the original macOS sandbox profile. It verifies all nested manifests and archived Git blobs, and applies the exact qualified cumulative changes in scratch. `--offline-only` cannot report a browser or database pass.

### Qualification target

- 110 exact V2 regressions: 96 software/reference and 14 PostgreSQL tests, unchanged.
- 12 new controller unit tests and 10 new browser contract unit tests.
- 10 native browser TAP tests, including the parent scenario and eight engine-specific subtests plus disabled mode. Both engines exercise the actual site. No skips accepted.
- Target **142/142**, `PASS_LOCAL_CONTINUOUS_NATIVE` only after all phases, actual publication acknowledgement, and private process/database cleanup succeed.

The six Chromium in-memory harness checks run here are separate supporting evidence, not an actual site qualification and not part of the 142 count. The current environment lacks PostgreSQL 16, the complete frozen checkout, the macOS launcher, and WebKit. All 96 baseline offline tests were rerun in a recovered offline tree (unrelated frozen dependencies may be sentinels there), with all ten V2 additions byte-matched to the archive. 12 controller tests, 10 JavaScript contract tests and six Chromium fixture checks passed. The full actual-site and PostgreSQL reruns remain to be executed on your machine.

## What the actual browser run does

The existing `test_full_mixed_native_read_across_unsettled_originals` scenario is run unchanged during the V2 regression phase. Only after it passes, the new browser harness inserts optional observers after each of its previously verified publications, preserving all original test assertions. A private instance of that same fixture (not a mock or a substitute ledger) starts a loopback HTTP server using the actual `RecordReader` and existing authenticated handler. The server independently replays the journal and exports immutable synthetic stage manifests that the browser uses as expected results. Each stage advances only on a fixed, one-time, private file request after the browser observes the previous stage. There are no external endpoints, process inspection inside the browser sandbox, arbitrary control commands, or direct database access from the browser.

| Stage | Actual expected movements | Hypothetical points | Pending original effects |
|---|---:|---:|---:|
| Opening | 49 | 188.30 | 3 (two reserved, one successor) |
| Successor | 50 | 191.30 | 2 (both previously reserved) |
| Late settlement | 52 | 201.30 | 0 |
| Withdrawal | Reader unavailable | Not displayed | No earned awards |

Both Chromium and WebKit test the opening, successor and final catalogue via the actual native routes. At each change, prior records remain exact and old pagination cursors fail stale; pending effects must not appear through the work check API. The final sweep visits all 52 work pages per engine (104 final detail-page checks), verifies the displayed values, category labels, allocations, evidence explanations and exact policy/evidence/result digests, including 27.30 Exceptional and 3.00/7.00 marginal awards. Contributor and target scoped API reads match the exact expected records, the actual contributor overlay is checked, and the guide must retain all 52 types and its shared-family explanation. 52 original award records represent 50 distinct category codes: A06 and C02 share A03/C07 pathways; proof/disproof and the two marginal E01 records exercise legitimate multiple distinct awards. A later-checked earlier submission remains protected in the underlying qualified synthetic evidence scenario. No additional duplicate fixture award is created for the two aliases.

After real SQL withdrawal, each engine goes back in browser history and opens a fresh detail page: the reader must settle to withheld, and ordinary legacy pages remain available. This does not claim that every browser necessarily performs a real BFCache restoration, nor instantaneous invalidation of an uninterrupted foreground tab before confirmation/expiry. No bypass of `CurrentCut` or the 120-second reader cut. A same-scope renewal may require one fresh navigation or a bounded restart of a stale pagination cursor. A stalled or unavailable same-cut page fails.

## Results and limitations

The results directory `continuous-native-results-<UTC timestamp>` is created in the extracted package. It includes `result.json`, logs per qualification phase, enabled/disabled native build logs, and the actual reconciled synthetic stage snapshots (if reached). Return `result.json` and any failed log, in particular `continuous_browsers.log` or `enabled-native.log`. Original repository remains untouched. Cleanup failures prevent a pass. Existing production Solution Points remain authoritative. No real-evidence calibration, unrestricted successor cuts across all families, overlapping corrections, new overlapping-cut restore qualification, concurrent legacy writers, deployed exclusivity, foreground capacity AC-02 or production authorization is established by this candidate.
