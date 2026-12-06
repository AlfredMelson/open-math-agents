# Contribution Points integrated engineering review

The four review slices preserve the [controlling acceptance requirements](acceptance.md). The integration branch combines the actual implementations. It is a runnable review checkout, without automatic deployment, migration or settlement.

| Slice | Draft and dependency | Review disposition |
| --- | --- | --- |
| Evidence and scoring | [PR #214190](https://github.com/lefttosolve2/open-math-agents/pull/214190) · `95c8aa05ac9c5b57c4833465e35cc6a55ffe27db` · official main | Ready for review. Offline only and no application caller. |
| Accounting and issuance | [Fork draft #1](https://github.com/AlfredMelson/open-math-agents/pull/1) · `db0e91b46c30a8cb5b19f1d86d5149be81524410` · foundation fork head | Ready for shadow review. Migrations are pending-review artifacts and fail closed outside the disposable scope. Real entitlement, effective cross-writer exclusivity and live writer authority remain blocked. |
| Processing and historical recognition | [Fork draft #2](https://github.com/AlfredMelson/open-math-agents/pull/2) · `0778f87cc68c234c2e00c0382c14ff79d1014c79` · foundation fork head | Ready for bounded source and checkpoint review. No hosted reader or production capacity grant starts automatically. Processing qualification failed in the prior replay and historical intake stays independently closed. |
| Native website and indexed publication | [Fork draft #3](https://github.com/AlfredMelson/open-math-agents/pull/3) · `80bb0dc22f82c7ea2aac068e0d7dadb53485b088` · accounting fork head | Ready for native integration review. Production flags default to disabled. The production record custody, origin/cache qualification and durable retirement procedure remain blocked. |

Intended merge order is the foundation, followed by accounting and processing in either order. The native slice requires accounting's publication schema. The fork draft bases show only each slice's own diff. After a prerequisite merges, recreate or retarget each remaining delta against the appropriate official revision after checking its exact diff and triggers. Do not merge the integration branch as one cumulative change.

## Run the exact native checkout

Use macOS with `sandbox-exec`, Python 3, Node 22.23 and the repository's locked dependencies. Reuse an existing PostgreSQL 16 binary for the enabled scenario. The launcher binds to loopback, uses credential-free synthetic repository/catalogue inputs and installs the shadow migrations only inside its fresh private Unix-socket cluster.

```sh
export CPV1_PG_BINDIR=/path/to/postgresql16/bin
# Optional, when using a separate installation from this checkout's package-lock.json.
export LTS_REVIEW_MODULES=/path/to/locked/node_modules
sh scripts/recognition-integration/launch.sh enabled
```

Open [the native Points Guide](http://127.0.0.1:8826/contributions/guide), [the contribution catalogue](http://127.0.0.1:8826/contributions), [the recognized benchmark](http://127.0.0.1:8826/contributions/fixture%3Ainterval-benchmark-efficiency), [the contributor's profile](http://127.0.0.1:8826/a/fixture-verifier), or [the exact hypothesis](http://127.0.0.1:8826/p/fixture-interval-cover.R1.H1). To compare the disabled state in a separate process:

```sh
LTS_REVIEW_PORT=8827 LTS_REVIEW_READER_PORT=8853 LTS_REVIEW_DESK_PORT=8851 \
  sh scripts/recognition-integration/launch.sh disabled
```

Stop the launcher with Ctrl-C to close only its scratch services. Optional signals to its displayed private publisher PID exercise reconciliation without a new movement (`USR2`) and withdrawal (`USR1`). The enabled case uses the ordinary application routes and the same authenticated server read contract proposed for later deployment. The test data does not supply a separate implementation.

## What the local lifecycle verifies

1. The source manifest fixes three observation bytes. Separate synthetic source, authority and ownership signers exercise the actual processor and published evaluator. A durable checkpoint holds one unsupported observation and an eligible benchmark with missing accounting. One independently attested benchmark produces 3.00 hypothetical points.
2. The database receives the evaluator's exact JSON bytes and result digest. Separate shadow roles record, authorize and apply exactly one movement. The known held valuation creates no movement. Transactional outbox capture, verified scope and independent reconciliation produce two 1.50 allocations. The recognized and held records both have `earned:false`.
3. The scoped PostgreSQL record view binds the exact content manifest to the reconciled incremental publication. Keyset paging and bounded work, contributor and target lookups serve the native records. Expired/revoked cuts withhold data, and stale cursors restart at the new cut. Existing Solution Points, proof signatures and catalogue pages keep their existing routes.

A282504 remains a real attributed transfer with no supported valuation. E01 can capture a published length improvement while incremental materiality remains unresolved. The earlier C07 registered-blocker experiment is separate. All 52 types remain documented, and pending or held outcomes carry no earned award. [Points guide](points-guide.md)

## Updated acceptance readback

| Gate | Review evidence and production limit |
| --- | --- |
| AC-01 | Isolated actual pipeline and native overlays outside producer transactions. No mathematical or checker changes. The existing software job adds one read-contract test. Effective hosted read permission and disablement are still unqualified. |
| AC-02 | The original 5% throughput and 10% p95/p99 thresholds and 12 s drain remain. The deferred qualification measured 28 pairs across four profiles, with no complete foreground pass and one one-commit overlap failure. Verified hosted admission and all six required profiles remain blocked. |
| AC-03 | Indexed reconciled PostgreSQL records and native no-store views work on loopback. Hosted ≥99% eligible successful reads, ≤300 s freshness, end-to-end tail latency, durable external epoch and CDN withdrawal remain unqualified. |
| AC-04–05 | E02 exact synthetic calculation and deterministic explanation. C07 prior synthetic experiment, transfer and E01 holds, no general live rule or Exceptional valuation. |
| AC-06–07 | Stable provider-qualified source identity and conserved synthetic shares verified. Real authorship, payout entitlement and complete joint authority still require evidence. |
| AC-08 | Same-purpose canonical intake and paired 029/030 shadow overlap guards pass tests. Effective cross-writer exclusivity remains an issuance blocker. |
| AC-09 | Historical lane has an independent closed gate, lower priority and rate-free fixture recovery. The sealed 20-publication/nine-dossier intake remains closed pending separate approval. |
| AC-10 | Exact valuation wire, role-separated journal, outbox, custody expiry recheck, idempotency and append-only correction verified in the shadow cluster. Canonical issuance authority and competing assessment resolution remain offline. |
| AC-11 | Prior exact restore and active candidate reconciliation, monotonic cursor and withdrawal exercises cover local behavior. Hosted custody, backups, restore and stale-cache withdrawal remain to be qualified. |
| AC-12 | Team review only. Existing operational and policy approvals remain required for any public rollout, intake or settlement. |

## Verification

- **Newly reproduced:** the integrated application builds and type-checks in both feature states. 47 network-denied Node tests cover the existing and new evidence, scoring, processing and native contract paths. Chromium and WebKit pass the native guide, scoped contributor, problem and hypothesis routes, and both test states. The enabled native view withholds withdrawn records while the ordinary pages stay available.
- **Newly reproduced PostgreSQL:** six independent accounting tests at the accounting draft, one independent scoped decision-read test at the native draft, and the integrated evaluator-to-outbox-to-page lifecycle. Separate local checks cover required authentication, pending and held records, keyset paging, stale generation and epoch withdrawal.
- **Local performance:** 20 warm reads per route on the integrated checkout measured a 22.50 ms p95 and 23.52 ms p99 for the catalogue and 12.00 ms p95 and 12.15 ms p99 for target recognition. This small loopback test does not qualify hosted tails or replace the failed processing qualification.
- **Inherited and pending:** the frozen historical cohort and prior qualified projection/recovery results remain sealed. Hosted publication, effective current writer authority, full processing qualification, and cross-writer exclusivity were outside the local experiment. No production migration or additional mathematical verification took place.

![Native integrated review shows the Substantive 3.00 hypothetical valuation and the absence of an earned award](native-valuation.png)
