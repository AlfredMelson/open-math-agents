# Project Shield local performance

**G24 fails the recovery comparison. Staging qualification is also blocked.** Four writers delivered 105.48 new receipts/s. Four workers with a simulated checker drained only 64.56 jobs/s. Recovery fell short even with incoming traffic stopped. Server p95 rose from 12.63 ms in the serial test to 73.89 ms under contention, exceeding the 50 ms ordinary target. Shield met the [serial budgets](budget.md). All 2,000 acknowledged entries survived reopening, exact retries preserved receipts, and the final deep audit was clean.

## Reproduce

From the repository root with Node 24.21.0 and OpenSSH, run each command separately on local storage.

```sh
node tools/shield/baseline.mjs
node tools/shield/benchmark.mjs
```

Measured on 12 December 2026 UTC on macOS arm64 with 10 available logical CPUs. Both harnesses use fresh synthetic identities, generated Ed25519 SSH signatures, a local key lookup and disk-backed SQLite in WAL mode with synchronous=FULL. The v1 control uses the existing live-mode SQL through the test D1 shim. Shield adds fullfsync=ON and uses the existing handler and store. The supplemental control below changes only the sync setting in the script. Tests ran separately on a shared host, so assigned CPU and disk bandwidth can vary.

```sh
cd tools/shield
sed 's/PRAGMA synchronous=FULL/PRAGMA synchronous=FULL; PRAGMA fullfsync=ON/' baseline.mjs | node --input-type=module
```

The Shield harness creates disposable keys, a signed three-target catalogue and private databases in a temporary directory. It submits in-memory requests directly to `handle`. It never calls a provider, site, remote verifier or publisher. It asserts each receipt against its envelope. Timings use nearest-rank percentiles. Ten warmups precede each serial sample. The 1.9 MB case has only 50 measurements, so p99 is its maximum.

## Serial cost

Times in milliseconds. One synthetic ASCII file per request across eight accounts. Shield uses 56,000 bytes for ordinary submissions. The v1 generator pads to within a few bytes of that size.

| Stage | n | p50 ms | p95 ms | p99 ms |
|---|---:|---:|---:|---:|
| v1 preparation | 200 | 3.43 | 4.83 | 6.48 |
| v1 server | 200 | 0.73 | 1.28 | 2.90 |
| v1 server, fullfsync enabled | 200 | 8.14 | 11.88 | 19.62 |
| Shield seal | 200 | 0.20 | 0.27 | 0.37 |
| Shield open | 200 | 1.58 | 1.79 | 1.91 |
| Shield sign and pack | 200 | 3.95 | 4.82 | 5.29 |
| Shield preparation | 200 | 4.15 | 5.12 | 5.57 |
| Handler outside admission | 200 | 0.47 | 0.65 | 0.96 |
| Durable admission | 200 | 6.54 | 12.16 | 15.78 |
| Shield server, complete handler | 200 | 7.02 | 12.63 | 16.49 |
| 1.9 MB seal | 50 | 2.62 | 3.13 | 3.34 |
| 1.9 MB open | 50 | 5.74 | 6.82 | 6.97 |
| 1.9 MB combined crypto | 50 | 8.36 | 10.02 | 10.09 |
| 1.9 MB server | 50 | 41.70 | 54.42 | 71.81 |

Shield preparation includes sealing, OpenSSH signing and request construction. The standalone open measures decryption and validation separately. The handler also opens the envelope during durable admission. The remainder includes SSH verification, key and request parsing and response construction. Percentiles are measured per stage and cannot be summed. No provider latency is included.

Summing isolated handler time gives 135.32 ordinary admissions/s, above the 20/s target. The whole benchmark loop including client work, independent decryption and receipt verification ran at 72.95/s. The original v1 control gave 1,165/s. With fullfsync enabled it gave 119.46/s. The much higher v1 latency with matching sync settings means the original comparison alone cannot isolate encryption overhead. The ordinary p95 limits were 10 ms for sealing, 20 ms for opening and 50 ms for acceptance. The 1.9 MB combined crypto p95 limit was 300 ms. Large requests ran at 23.29/s of server time.

## Contention and recovery

Four Node worker threads each opened an independent connection to one private database. Each wrote 500 unique 56,000-byte submissions, with one request in flight per writer across 64 synthetic accounts in a single scope. Every tenth request was retried with a fresh signature and nonce. Each writer switched wrapping and signing keys halfway through, retained old decryption keys and retried the preceding envelope. A temporary SQLite trigger on each connection aborted one job insert under load. Each returned 503, left no receipt and succeeded on a freshly signed retry.

| Stage | n | p50 ms | p95 ms | p99 ms |
|---|---:|---:|---:|---:|
| Server, new acknowledgements | 2000 | 13.89 | 73.89 | 276.67 |
| Durable admission | 2000 | 13.32 | 73.23 | 276.21 |
| Time entering BEGIN IMMEDIATE | 2000 | 1.27 | 63.17 | 257.81 |
| Server, exact retries | 204 | 11.56 | 96.07 | 271.79 |
| Receipt to first claim | 2000 | 23718.00 | 30002.00 | 30703.00 |
| Worker with simulated verdict | 2000 | 28.98 | 169.06 | 797.95 |
| Release authorization | 200 | 2.00 | 2.21 | 3.31 |
| Release commit | 200 | 14.48 | 21.68 | 25.70 |
| Idempotent replay | 200 | 2.27 | 2.62 | 3.10 |
| Read published record | 200 | 3.94 | 4.54 | 6.26 |

The burst delivered 105.48 new receipts/s over 18.96 s including signing, retries and worker startup. The slowest new acknowledgement took 1321.02 ms in the handler. Transaction entry includes waiting for the SQLite writer lock. An earlier run with separate nonce persistence reached 61.24 receipts/s, with burst p95 of 148.83 ms. The candidate commits the nonce and admission together. Timing differences between runs also reflect host load.

The harness checked every returned ID, sequence and receipt hash against durable rows after closing the writers, enforced contiguous sequences, counted authenticated submission records and verified the paginated signed log. All 204 acknowledged retries matched exactly. There were no unexpected errors or duplicate sequences. The four injected failures are excluded from successful request percentiles and included in burst wall time.

Workers were stopped until all 2,000 files were queued. The oldest was 18.91 s old when recovery began. Four fresh connections checked the recovery checkpoint and processed the backlog in 30.98 s (64.56/s). This was 0.61× the separate burst rate and failed the recovery comparison. Until representative combined-load tests establish a safe sustained rate, the observed ingress capacity alone cannot justify rollout. Each job used the real claim, read, authenticated decryption, recheck and result persistence. A synthetic prefix check replaced Lean. Ingress had stopped, so this does not demonstrate recovery during sustained traffic.

The harness generated separate comparison and release signatures for every tenth receipt and checked 200 commits, 200 idempotent replays and 200 local reads. It measured 42.90 complete cycles/s. The comparison evidence was synthetic. Reopening against the latest recovery checkpoint took 14.26 ms. Deep audit took 6.20 s (322.50 receipts/s), with zero missing jobs or objects, errors or release mismatches.

## Resource planning

The serial handler averaged 4.01 ms of process CPU per ordinary request and 34.14 ms per large request. The burst used 13.74 CPU-seconds including client work, followed by 11.79 for simulated verification, 2.60 for the release cycles and 6.22 for audit. Node peak RSS across phases was 638.52 MiB including worker threads. Concurrent throughput uses completed work divided by elapsed phase time. Per-stage rates in JSON are inverse mean durations.

Ordinary database page allocation after 210 inserts was 17,244,160 bytes, 1.35× the v1 12,746,752 bytes. The 1.9 MB envelope occupied 2,534,748 bytes. The burst used 152,163,717 bytes of envelopes and 165,298,176 bytes of allocated database pages after processing. At that mix, budget approximately 82.65 MB of pages per 1,000 retained submissions. The 2 GB rolling site quota counts encoded envelopes, permitting about 26,287 ordinary files or 789 large files per day before other constraints. At that ordinary limit and measured page ratio, 30 days of retained data would require roughly 65.18 GB before WAL and replicas. This illustration assumes linear growth, unchanged file mix and no expiry.

The measurements omit child-process CPU and memory, the network, identity service, independent witnesses, backup copies, storage headroom, real Lean execution, human review and external publishing. Pricing and a defensible production capacity estimate require those inputs. The temporary abort tests transaction rollback. Power loss, stale replicas, full disks, key loss and off-site restoration remain untested here.

## Before any pilot

Measure representative peak demand first. Stage a mixed-scope workload for at least an hour at twice that peak, with concurrent ingress, workers, publication, retries and recovery. Verify p99 ≤ 2 seconds, availability ≥ 99.9%, stable queue age, no cross-scope stalls and recovery faster than ingress. Compare protected and current Lean throughput using identical caches, memory, deadlines and inputs, requiring at least 95% of current throughput. Check disclosure, priority, receipt continuity and exactly-once effects independently. The single-scope, separate-phase run cannot establish those properties.
