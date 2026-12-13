# Project Shield local performance

**G24 still fails.** Recovery exceeded the 125% target, but mixed admission p95 exceeded the 50 ms budget. A separate small Lean comparison also missed the 95% target. The protected store processed **401.14 synthetic jobs/s** with ingress stopped and **203.21 jobs/s** while receiving new work. The original implementation managed 64.56/s with ingress stopped. Each job still checked and reopened the authenticated package before recording its result. The storage measurements use a simulated checker. The [qualification budgets](budget.md) also require representative staging and matched Lean throughput.

## Reproduction

Run each command separately from the repository root with Node 24.21.0, OpenSSH and local disk. These runs used macOS arm64 with ten available logical CPUs. The timing samples are sensitive to competing CPU and storage use.

The main tables below record the initial qualification with the revised queue and lock policy, before the final witness-expiry, audit and operator comparison guards and a one-millisecond advance of the synthetic key rotation window. The benchmark supplies no remote witness.

**Closing rerun with those guards.** The ordinary four-writer run achieved 99.12 receipts/s at 50.73 ms p95 and drained at 504.65 jobs/s with ingress stopped. The extended run's separate burst achieved 106.49 receipts/s. During the first 3,520 completions over 15.54 s, 1,123 new receipts arrived and 208 releases completed. Recovery reached 226.53 jobs/s against 72.27 new receipts/s, reducing the backlog by 2,397. Each of five subintervals drained work. Across all 3,520 live admissions p95 was 70.04 ms and p99 was 151.06 ms. All 7,040 receipts and 704 publications passed the closing audit. These are short local trials with simulated validation. The latency and Lean gates still fail.

```sh
node tools/shield/baseline.mjs
node tools/shield/benchmark.mjs
node tools/shield/benchmark.mjs --mixed
node tools/shield/benchmark.mjs --extended
node --test tests/shield-recovery.test.mjs
```

The benchmark uses a fresh temporary directory, disposable signing and wrapping keys, generated OpenSSH signatures and a local identity lookup. It invokes the real handler directly with synthetic requests. The storage and verification threads use independent SQLite connections. The control exercises the existing site SQL through its test shim. No network service, real user work, live accounting or external publisher participates.

## Four writers and four recovery workers

Each writer sends 500 unique synthetic 56,000-byte submissions to one named target. The test includes 204 exact retries with new nonces, a key rotation and four injected insertion failures. Each failure leaves no receipt and a fresh authenticated retry succeeds. Burst throughput includes client work, failures, retries and worker startup. Handler latencies exclude client preparation and failed requests. The recovery phase begins after all acknowledgements.

| Measurement | Original Shield | Revised Shield |
|---|---:|---:|
| Burst, new receipts/s | 105.48 | 97.05 |
| Handler p50 / p95 / p99, ms | 13.89 / 73.89 / 276.67 | 27.14 / 40.86 / 48.86 |
| Writer lock acquisition p95, ms | 63.17 | 17.39 |
| Exact retry p95, ms | 96.07 | 33.72 |
| Drain 2,000 jobs, seconds | 30.98 | 4.99 |
| Recovery jobs/s | 64.56 | 401.14 |
| Recovery / separate burst | 0.61× | 4.13× |
| Release cycles/s | 42.90 | 51.30 |
| Reopen against full checkpoint, ms | 14.26 | 20.58 |
| Deep audit, receipts/s | 322.50 | 314.35 |

The revised run traded a lower burst rate and a higher median latency for a shorter tail. All 2,000 acknowledgements matched durable sequence numbers, IDs and leaves. The signed log checked across pages. All 200 release approvals committed once, replayed idempotently and returned the expected package. Reopening and deep audit found zero missing records, release mismatches or integrity errors. The comparison and validation digests were synthetic.

The four workers completed 125 batches of 16. Batch latency p50 / p95 / p99 was 155.95 / 173.04 / 179.69 ms. In the subsequent release phase, p95 was 3.80 ms for authorization, 8.50 ms for commit, 4.26 ms for replay and 7.41 ms for the authenticated published read. The server reauthenticates replays against the immutable committed authorization without acquiring a writer lock. Competing first publications recheck the release row under the lock.

## Serial cost

Times in milliseconds after ten warmups, using nearest-rank percentiles. The 1.9 MB p99 is the maximum of 50 measurements. The site controls are retained from the original same-host investigation.

| Stage | n | p50 | p95 | p99 |
|---|---:|---:|---:|---:|
| Site handler, synchronous FULL | 200 | 0.73 | 1.28 | 2.90 |
| Site handler, also fullfsync ON | 200 | 8.14 | 11.88 | 19.62 |
| Shield seal | 200 | 0.15 | 0.20 | 0.21 |
| Shield authenticated open | 200 | 1.36 | 1.62 | 1.71 |
| OpenSSH signing and request preparation | 200 | 3.67 | 4.30 | 4.50 |
| Durable admission | 200 | 6.27 | 7.50 | 10.28 |
| Complete Shield handler | 200 | 6.63 | 7.98 | 10.71 |
| 1.9 MB seal and open | 50 | 10.24 | 16.22 | 16.28 |
| 1.9 MB complete Shield handler | 50 | 39.69 | 89.23 | 113.81 |

The ordinary serial loop processed 79.76 submissions/s including client work, an independent open and verification of every receipt. The handler alone processed 145.84/s of measured handler time. Both clear the 20/s local minimum. Ordinary sealing, opening and handler p95 met the 10, 20 and 50 ms budgets respectively. Large-file combined crypto p95 met the 300 ms limit.

## Recovery during live synthetic ingress

The extended run seeded 3,520 receipts across two named targets, then started four writers, three recovery connections and a separate publisher against the same database. Each writer had one request in flight. They added another 3,520 receipts from fresh accounts while rotating keys, retrying requests and injecting four more rollback failures. The publisher approved, signed, committed, replayed and opened every tenth receipt. The shorter `--mixed` mode uses 2,000 initial and 2,000 new receipts with the same concurrency.

Measure from worker startup until durable completions equal the initial backlog size. This includes lock waits and pauses. The measurement ends while new receipts still arrive. The five equal time intervals below show the backlog declining throughout those 17.32 seconds. Counts use completed batches and acknowledged requests, so in-flight operations at each boundary can shift individual counts.

| Interval | New receipts | Completed jobs | Completed release cycles | Net queue reduction |
|---|---:|---:|---:|---:|
| 1 | 245 | 672 | 42 | 427 |
| 2 | 286 | 768 | 50 | 482 |
| 3 | 276 | 688 | 52 | 412 |
| 4 | 266 | 688 | 47 | 422 |
| 5 | 247 | 704 | 47 | 457 |
| Total | 1,320 | 3,520 | 238 | 2,200 |

Recovery ran at **203.21 jobs/s** while ingress ran at **76.21 receipts/s**. This is 2.67× concurrent intake and 2.06× the preceding separate burst of 98.59/s. Both exceed the 1.25× target for this synthetic profile. Across the entire mixed phase, including time spent waiting for new work, 7,040 jobs finished in 56.10 seconds. Both scopes had 3,520 first claims each. Maximum time to first claim was 35.93 and 35.92 seconds respectively, including the initial worker outage.

**Mixed admission latency missed the ordinary budget.** Over all 3,520 new acknowledgements, p50 / p95 / p99 were 42.17 / 70.63 / 162.30 ms. The longest took 1.39 seconds. Writer lock acquisition alone reached 44.50 ms p95. All 356 mixed-phase retries matched exactly. Reopening against the latest recovery checkpoint took 48.12 ms. Deep audit of 7,040 receipts and 704 publications took 21.00 seconds and reported zero errors, missing objects or mismatches.

Two supplementary local trials used 2,000 initial and 2,000 live submissions. Increasing the background lock delay and spacing full batches by another 12 ms gave 119.29 jobs/s and 96.80 ms mixed p95. That policy was discarded. Keeping the candidate unchanged and limiting live admission to two writers gave 35.20 ms p95 and 289.55 jobs/s while 52.41 receipts/s arrived. This is worth testing on staging. These shorter workloads cannot replace the four-writer result. Both audited cleanly.

## Storage and transaction behavior

In a single-connection profile of 64 original jobs, lease commits took 228 ms and result writes including their commits took 254 ms. Two authenticated opens per job took 305 ms. Queue selection took 3.5 ms. The query plan used the runnable and receipt indexes plus a temporary sort. The small share of time spent on selection favored retaining those indexes. Batching reduced both repeated syncs and selection calls.

SQLite uses local WAL, synchronous FULL, fullfsync ON and secure deletion. Admissions remain individually durable. Increasing the automatic checkpoint interval from 1,000 to 4,096 pages amortizes checkpoint work without changing commit synchronization. With 4 KiB pages that trigger is about 16 MiB. Long-lived readers can pin more WAL space. The lock retry loop applies only to initial writer acquisition, sleeps between attempts, gives admission a head start on background work and preserves the 15-second timeout. Transaction callbacks and uncertain commits are never automatically repeated.

`Store.workBatch` accepts 1–16 jobs. It leases the next runnable receipts in sequence, commits, checks them outside the write transaction, then reopens the authenticated bytes and conditionally persists each live verdict in a second transaction. It caches the parsed RSA key within the batch only. It still resolves current key material and checks revocation for each open. Withdrawal, replacement leases and expiry win over stale completions. An interrupted batch can leave several leased jobs until expiry. The actual operator uses one job because a single real check can consume nearly the one-hour lease. Use larger batches only when the total checked runtime is bounded safely inside the lease.

Recovery checkpoints hash the complete requested action prefixes and receipt head in one read snapshot. Reusing an in-memory digest across a restore could hide a changed prefix. The validation path therefore rereads committed history. The queue instead uses the existing runnable and receipt indexes to limit selection to immediately available rows. It sorts by authoritative receipt sequence. Neither completion order nor a worker's local clock establishes priority.

## Paired Lean check

A separate warm host trial alternated the original `check.sh` and the protected export and replay path over six matched synthetic proof and disproof jobs each. Both used the same inputs and Lean 4.33.1 caches on macOS arm64. Direct checking took 6.93 seconds (0.866 jobs/s), versus 15.50 seconds (0.387 jobs/s) with export and replay. Protected throughput was **44.69%** of direct checking. These tiny cases exclude Docker, a real Mathlib workload and network costs. They show meaningful overhead and leave representative parity unqualified.

## Resource limits and staging

The extended store allocated 582,828,032 bytes of database pages. Peak process RSS was 982.52 MiB including Node worker threads. These figures exclude additional WAL space, external processes, escrow, replicas, backups and Lean. The rolling 2 GB site quota counts encoded envelopes. At about 76,081 bytes each it limits ordinary submissions to roughly 26,287 per day before other constraints. A burst rate measured for seconds cannot be extrapolated to a day of admissions.

Before any pilot, establish actual demand and exercise a representative mix for at least one hour at twice observed peak demand. Measure protected and existing verification with identical Lean inputs, caches, memory limits and deadlines. Require at least 95% of existing throughput, p99 at most two seconds, availability at least 99.9%, stable queue age and no cross-scope stalls. Include identity service costs, witness traffic, publication, backup, review, recovery, disclosure checks and independent receipt and priority reconciliation.
