# Left to Solve — All-family original settlement continuity

**Status: local qualification candidate.** The exact Native Revision Browser V2 archive (294 tests, PostgreSQL 16.16 and both Chromium/WebKit, user-reported passed) is retained byte-for-byte. This package qualifies only the next *original settlement continuity* gate, not unrestricted writer activation. No migration or native application code is changed, no external database, GitHub access or installation. All funds/points in the rehearsal are synthetic. No points earned.

## Run on your existing Mac

From the same local `open-math-agents` repository used for the previous runs, after extracting to Downloads:

```sh
python3 ~/Downloads/lts-all-family-settlement/run_settlement.py --repo .
```

Expected final status `PASS_LOCAL_ALL_FAMILY_ORIGINAL_SETTLEMENT`, **307 tests** (294 inherited + 12 new offline + 1 new mandatory real PostgreSQL integration test). This status requires every inherited phase and the new live test to pass without skips or failure, with the original checkout untouched. Logs and `result.json` under `settlement-results-<UTC>/`. The live log contains `ALL_FAMILY_STAGE` and `ALL_FAMILY_SETTLEMENT_OK` records. The same optional `--pg-bin`, `--modules`, `--playwright-module`, `--output` remain available. `--verify-only` checks and compiles the nested runner, not the database. `--offline-only` cannot qualify actual writer behavior. Existing PostgreSQL 16, Node 22, Python 3.11+, locked native dependencies, both installed browsers and macOS isolation are required. No installation or network.

## Why this is the next gate

The qualified opening cut has 51 original recognition valuations: 43 ordinary expansion, six combined E02 and mathematical, two E01 marginal. The prior 52-movement mixed fixture delayed only expansion and marginal settlement. Migration 053 separately qualifies a protected legacy release; migration 054 qualifies expansion corrections. This new integration combines the actual fixture sources under migrations 053 and 054, with an outstanding original from **each** family and nonempty protected legacy inventory in the same disposable database. All preceding phases run unmodified. No real valuation can be activated outside these exact synthetic fixtures. The existing SQL explicitly prevents new non-expansion successor admissions; do not remove that fence to pass this test.

| Stage | Recognition movements | Pending recognition | Authorized recognition | Released protected legacy | Outstanding protected legacy |
|---|---:|---:|---:|---:|---:|
| Parent | 47 | 4 | 49 | 0.50 | 4.00 |
| Expansion successor, before older settlement | 48 | 4 | 50 | 0.50 | 4.00 |
| After concurrent older settlements | 52 | 0 | 52 | 2.50 | 2.00 |

Expected total completed recognition: **201.30 hypothetical points**, independent of the separate legacy shadow ledger. Expected outstanding original recognition value immediately before settlement is derived from the exact retained source bytes; no discretionary value or problem-level cap. The test deliberately preserves the first 3.00 marginal increment and delays the 7.00 increment. Mathematical and marginal originals are authorized in the parent; expansion and E02 are authorized only after the successor. Each entitlement retains its original cut. The actual SQL fence must reject three malformed non-expansion substitutions without mutation. These are negative checks, not genuine positive non-expansion successor fixtures.

After successor activation, seven synchronized invocations exercise the four old family settlements, a duplicate automated retry and two protected legacy release retries. Exactly four new movements and one legacy release must occur. The exact independently retained reservations, work IDs, policy, source values, comparison units, authorization bindings and per-beneficiary allocations are reconciled via the existing qualified `verify_overlap`/`verify_rotating` replay plus the new independent census check. The legacy projector is verified separately using its 64-row limit, exact five-event receipt, drained outbox, exact replay and beneficiary totals. Finally withdrawal must reject new authorizations and preserve both ledgers and reservations. No inference of actual simultaneous lock wait counts, actual production throughput, or instantaneous browser updates is made.

## Workspace evidence and remaining limits

The 12 new offline tests exercise the independent settlement census and fail-closed checks for missing family, changed valuation bytes, duplicate movement, omitted reservation, changed authorization cut/ID, incorrect beneficiary projection, lost unit and lost authorization. They use synthetic minimal values, not a live PostgreSQL server. The real PostgreSQL test reuses the already qualified fixture generators and exact frozen SQL; it remains **NOT RUN** here, pending the Mac run. No PostgreSQL 16 server or complete macOS launcher is available in this workspace. The package verifies the exact qualified nested archive and extends its phase pipeline. `universal_writer_activation_qualified` remains false even on success.

The next implementation step is family-specific successor staging and atomic admission, including independent durable mathematical/E02 bindings and E01's persistent low-water frontier, all using permanent shared reservations and exact older authorization rights. The existing nonposting universal successor compiler is not itself sufficient authorization; the non-marginal positive bindings in its fixture are not independently evaluated in that compiler. General multi-family corrections, actual production custody/completeness, deployed legacy SQL/KV writer exclusivity, real calibration and AC-02 capacity qualification remain separate. Existing Solution Points are still authoritative in production. Do not deploy or issue points based on this qualification.
