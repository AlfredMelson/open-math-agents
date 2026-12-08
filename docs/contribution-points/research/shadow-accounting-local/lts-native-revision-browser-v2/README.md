# Left to Solve — Native Revision Browser Qualification V2

**Status:** corrected additive local qualification candidate. Native Revision Publication V2 passed all 248 tests on PostgreSQL 16.16 and Chromium/WebKit, as reported by the user. The first browser package passed 266 tests and failed at the opening full work-record API request (HTTP 400); twelve subsequent subtests timed out. The frozen API intentionally forbids full work/list reads. This revision repairs only the browser harness, retains the previously qualified baseline byte-for-byte, and adds 13 offline checks. The 31 offline controller/contract cases passed here; the 15 live browser cases remain unqualified. Universal writer activation remains fenced. Nothing is issued or deployed.

## Run on the same Mac

Extract the package to Downloads. From the same local repository used for the previous qualification:

```sh
python3 ~/Downloads/lts-native-revision-browser-v2/run_revision_browser.py --repo .
```

This reruns the exact 248-test V2 baseline and adds 10 Python controller cases, 21 Node contract cases and 15 actual native browser tests (outer test plus seven subtests per browser). Target **294 tests**, zero failed/skipped. Expected final status: `PASS_LOCAL_EXPANSION_REVISION_BROWSER` with `native_revision_browser_qualified=true`. The package integrity command `--verify-only` only compiles and verifies the nested pipeline, not the database or browsers. Run `--verify-only` by itself if a package integrity check is desired. Existing macOS, PostgreSQL 16, Node 22, locked dependencies and both installed browser engines are required; no network or installation. Optional `--pg-bin`, `--modules`, `--playwright-module` and `--output` remain available. `--offline-only` cannot qualify actual browser behavior.

## V2 repair: preserve the public API boundary

The exact frozen handler is `app/api/recognition/route.ts`, blob `d7613cd5992dd1fa60027b4173af8e8b1c08088d` at commit `7b89561ebeec8b0fd1d224c8a0363128371f9de8`. The browser must use server-rendered native work and catalogue pages, `check=1` for cut-only confirmations, and full `target`/`contributor` queries (limit <=4). Full work/list API reads must return HTTP 400, including after withdrawal. The repaired live harness explicitly checks those denials without weakening security. Valid withdrawal requests must return 503 with no leaked payload. Work-detail and catalogue DOM checks, scoped full record comparison, exact digest bindings, history, allocations, unrelated records, both browsers and cleanup requirements remain intact. Each stage now stops at its first failing subtest, preserving the original failure rather than advancing the publisher or creating spurious history timeouts. No success can be reported when a stage is skipped or incomplete.

New offline route tests execute the frozen GET handler with only import resolution changed, a verbatim native selector excerpt and a deterministic reader test double. When run in the actual qualification, the route source is checked against its Git blob and the selector excerpt must equal the corresponding definitions in the prepared checkout. The tests reproduce the original 400, validate work/list cut-only responses, permitted scoped reads, malformed requests, disabled/missing/stale results, withdrawal, and the repaired browser helper's requests and rejection of forged/leaked payloads. These are endpoint contract tests, not actual PostgreSQL/browser results.

## Evidence and scope

The actual, previously passed revision-publication PostgreSQL test is rerun unmodified during the inherited phase. After the inherited real browser stage closes its processes, this package creates a second disposable scratch commit. It adds a fixed synthetic browser service and modifies only the scratch test fixture's token selection (random private token for the second launcher) and the scratch launcher's service entrypoint. No accounting or scoring source changes, no SQL migration edits, no production connections, no issuance. Existing 10 browser regressions still execute in full. The second service subclasses the exact qualified fixture and exposes the real independently certified `RecordReader` via the same loopback-only native app launcher. Its stage controller accepts only seven fixed private-file commands, one per stage, and requires cleanup before the final acknowledgement. No browser mocks, API interception, fake server data or credentials in browser tests. The browser request route merely denies non-loopback external traffic.

| Stage | Revised work | Unrelated work | Current public heads | Journal movements |
|---|---:|---:|---:|---:|
| Opening | 10.00 | absent | 1 | 1 |
| Successor, old correction outstanding | 10.00 | 3.00 | 2 | 2 |
| Decrease | 3.00 | 3.00 | 2 | 3 |
| Ownership transfer | 3.00 | 3.00 | 2 | 4 |
| Restore amount | 10.00 | 3.00 | 2 | 5 |
| Full reversal | 0.00 | 3.00 | 2 | 6 |
| Withdrawal | unavailable | unavailable | withheld | unchanged |

Both engines verify exact native detail labels, current allocation rows, original contributor attribution, exact historical amounts and beneficiary allocations, evidence disclosure references, latest rule/policy/result digests, catalogue census, scoped public API records, mobile horizontal overflow, no earned awards, history restoration and fail-closed withdrawal. The ownership-only revision must change the current allocations despite the unchanged total; the full reversal must show zero, no current allocation, and all prior references. The unrelated record must stay byte-for-byte identical. The existing CurrentCut lifecycle revalidates restored/hidden pages and expires old certificates; it does not promise immediate foreground cross-tab push updates. On history restoration, a withheld old view or a newly fetched exact current view is acceptable; visible stale amounts/allocations/history are not. No test establishes instantaneous push invalidation or a general mixed-family correction reader.

Results under `revision-browser-results-<UTC>/`: `result.json`, inherited evidence and logs, `revision_browser_control.log`, `revision_browser_contract.log`, `revision_browsers.log`, separate `revision-browser-launch/enabled-native.log`, `revision-stage-1.json` through `revision-stage-7.json`, `revision-finished.json`. Stage audits distinguish current heads from underlying journal movements and record the independently replayed totals. If the second launch or test fails, preserve the earlier phase evidence and return nonzero; do not treat it as qualification. The existing qualified migration bytes must remain unchanged.

## Verified in preparation workspace

10/10 controller cases and 21/21 browser-contract cases passed. The 21 include eight original stage-data checks, two fail-fast checks, eight tests executing the exact frozen API handler and three tests exercising the repaired browser helpers against that handler with a test-double reader. The endpoint contract uses artificial payloads; the live browser suite still requires real PostgreSQL and the native application. The offline checks exercise exact sequence, stale/forged data, same-total wrong ownership, duplicate head, incorrect reversal, unrelated changes, early/future commands, symlink rejection and incomplete finish. No real PostgreSQL server or macOS sandbox launcher in this workspace; these tests are not a live DOM or PostgreSQL result. `evidence/` contains the offline logs. The exact immutable baseline ZIP is pinned by SHA-256 `039cdea7cebe183ab94aae3d2f8344224d6cbbc89ee2e992c12ccc03ae929f78`.

## Remaining gates

Universal writer activation, native mathematics/efficiency corrections, marginal E01 successor activation, general cross-family rotation and correction lifecycle, production evidence, legacy concurrency/exclusivity, actual calibration and AC-02 capacity qualification remain unqualified. The bounded expansion revision history limits of migration 055 remain unchanged. Production and real point issuance are not authorized. No new Solution Points or Contribution Points are issued by this package.
