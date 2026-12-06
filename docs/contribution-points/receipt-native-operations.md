# Receipt-native processing qualification and recovery limits

**AC-02 remains failed and hosted qualification is on hold.** The receipt-native experiments use local disposable inputs. A lower custody or processing cost can justify reviewing an isolated qualification plan. Production headroom, safe admission and historical progress each require separate evidence. [Current acceptance register](acceptance.md)

## Frozen foreground protocol

The controlling six-profile workload comes from `c5c1fc280:scripts/recognition-trc1/processing_benchmark.py` (`PROFILES`, `paired_effect`, `summarize`). That script’s initial run used seven pairs. Its corrected qualification driver, `c5c1fc280:scripts/recognition-remediation/processing_qualification.py`, fixes `PAIR_COUNT = 11` against the same profiles. Use all six profiles, in the order below, with 11 valid adjacent baseline/candidate pairs each. The baseline uses the same synthetic publisher, artifact identities, source schedules, mirror, quotas and monitoring with recognition disabled. Only the candidate admits the reviewed recognition processor. Each publisher performs the same subject hashing, write, file fsync and atomic rename, with no recognition call or wait in the timed loop.

| Profile | Prospective publications | Prestaged synthetic history | Exact cross-lane duplicates | Sleep after each publication |
| --- | ---: | ---: | ---: | ---: |
| Normal | 240 | 0 | 0 | 0.8 ms |
| Heavy | 850 | 0 | 0 | 0 ms |
| Saturation | 1,250 | 300 | 60 | 0 ms |
| Historical overlap | 400 | 200 | 60 | 0.2 ms |
| Locked-sink outage | 400 | 0 | 0 | 0.2 ms |
| Backlog recovery | 350 | 130 | 60 | 0.2 ms |

Fixture subject `n` uses identity `synthetic:work-<n>` and SHA-256 of UTF-8 `immutable subject <n>`. The first 60 historical subjects, where present, duplicate the first 60 prospective subjects. Remaining historical subject numbers are the prospective count plus the historical position. Delivery receipts still cover both lanes with distinct lane/sequence coordinates and a SHA-256 canonical envelope. The outage takes a 280 ms fixture database lock. Backlog recovery forces one crash immediately before commit and one immediately after commit but before acknowledgment, with expected persisted prospective checkpoints 0 and 1 and historical checkpoint 0 at both injected exits. Every drain must complete within 12 seconds of foreground completion and account for every unique item and duplicate delivery. Collect both lane ages as a separate measure.

Alternate baseline-first and candidate-first within each profile. The baseline starts first when the zero-based profile index plus the zero-based pair index is even. Time foreground throughput across the whole publisher loop, including pacing. Time each individual publication before its sleep. Use nearest-rank p95 and p99 in milliseconds, rounded to three decimal places by the frozen `timings` helper. For each profile use its paired median baseline-relative effect and 10,000 seeded bootstrap resamples, with seed `26061993 + profile_index` reset for each metric. Use the central 90% interval with the frozen empirical index calculation. Positive values are adverse. Throughput loss is `100 × (1 − candidate / baseline)`. Each tail increase is `100 × (candidate / baseline − 1)`. To pass, each upper interval endpoint must be at most 5% for throughput and 10% for each of p95 and p99. A median over its margin fails. An in-margin median with an upper bound outside the margin is inconclusive. Keep failed or incomplete pairs in the record and hold any profile without 11 valid pairs.

Independently preserve the surprise-overlap screen. Verify that at least one receipt commits before the independent producer starts, that each overlap actually withdraws admission, that pause is acknowledged within 50 ms, and that at most one recognition transaction commits at or after the independently observed foreground invocation. Timestamp the invocation and commits with a shared clock or a separately calibrated observer that reports uncertainty. A source change signal observed after foreground startup cannot prove the one-commit guard. For the distinct deferred-recovery trace, also preserve its 12-second measurement from the first valid recovery grant. Report grant wait separately, alongside the full protocol’s foreground-to-drain measurement.

## Existing performance evidence

| Experiment | Measured result | What remains unresolved |
| --- | --- | --- |
| Earlier three-pair shared-host isolation diagnostic | Heavy median foreground throughput fell 12.9% and p99 increased 28.3%. The producer had zero recognition calls, waits and retries. | These are changes in arm medians from a separate five-profile diagnostic. They do not identify the cause of the interference or qualify AC-02. |
| Corrected six-profile, 66-pair shared-host run | Heavy throughput loss +25.09%, p95 +83.33%, p99 +86.55%. No whole profile passed. All 66 drains finished within 12 seconds, worst 11.43 s. 45,320 deliveries comprised 43,340 unique items and 1,980 exact duplicates. | Separate fixture volumes and sampled CPU suspension still shared a physical host. The 10 ms/100 ms CPU stop target allowed a measured 21.08 ms peak. Individual worker peak RSS was 30,654,464 bytes and peak transient WAL 4,152,992 bytes. These measurements do not supply a hard group budget or causal explanation. |
| Later deferred, four-profile, 28-pair diagnostic | No whole profile passed. All drains completed within 0.150 s from a new recovery permit. Pressure was observed in all 21 overlap trials. Saturation pair 4 recorded two commits 0.116 and 0.430 ms after foreground start, with pause acknowledged at 0.485 ms. | The worker only saw a late local pressure signal. The history lane stayed closed. The locked-sink function test did not supply paired outage coverage. |
| Integrated five-run local deferred diagnostic | Staged memory-backed inputs, 1,250 prospective deliveries, 157 held E02 fixtures, one admitted 16-record page before withdrawal. The interrupted page made no writes. Post-resume work took 70.60–83.14 ms, peak RSS was ≤61.5 MiB, observed WAL 4,313,672 bytes and final SQLite 2,285,568 bytes. | This excludes source acquisition and concurrent foreground processing. It cannot provide an end-to-end capacity bound. |

The four-profile diagnostic used seven pairs each. Its exact rows were normal `(240 foreground, 0.8 ms, 240 staged prospective, 0 held history)`, heavy `(850, 0, 850, 0)`, saturation `(1,250, 0, 1,250, 300)` and interrupted recovery `(350, 0.2 ms, 480, 130)`. It used a private controller, one permit of at most 512 deliveries and a 12-second permit ceiling. This diagnostic deliberately used a different admission and staging topology. [Integrated evidence](acceptance.md#validation-evidence)

The raw archived inputs below are independently hash-checked from the frozen Git tree. Reproduce the readback without starting a workload using `git show c5c1fc280:<path> | shasum -a 256`.

| Path at `c5c1fc2803e9636e3bd7be0358addd3fb5dceee6` | SHA-256 |
| --- | --- |
| `docs/recognition-qualification/isolation-measurements.json` | `8fd6462efb2ed797af9fb5ef462a280a0811956f47d2dce28a71573688178470` |
| `docs/recognition-remediation/processing-corrected-measurements.json` | `2149a5b293ad1346c23bc7a89492a1a2af52fb271b297244fd5af934cdd46e91` |
| `docs/recognition-final/deferred-measurements.json` | `f5f68f106cb4554a501510f58c04a06056d6ed97c53340d1061098101b7d0f22` |

## Mixed retained-evidence diagnostic

The bounded candidate was exercised against the exact runtime at `19dbd7e086e124c5b2361d6180eb40866cf73aeb`, using the extended diagnostic beside that runtime. Five repetitions of each input mix alternated which ran first. Every invocation used a fresh Node 22.23.5 process and disposable SQLite store on a macOS arm64 host under operating-system network denial. The OS filesystem cache was left intact.

Each trial timed source acquisition from three retained public PRs (#19919, #25875 and #34263), including 640,005 bytes of pinned projection reads, exact Git witnesses, and existing lexical measurement. Git and Python child work is included in acquisition wall time. Reported RSS is for the main Node process. The 1,250-observation workload combines those three real observations with synthetic inputs. Real records preserve their pending values and original dispositions. Unique inputs contain 1,250 distinct facts. The reuse mix delivers the same synthetic E02 observation 157 times and stores 1,094 distinct facts. Two separate synthetic overlap scopes assert a stable one-pool duplicate disposition and a symmetric hold for competing benchmark contexts.

| Stage | Unique median (range), ms | Reused median (range), ms |
| --- | ---: | ---: |
| Real retained source acquisition | 673.81 (654.34–769.03) | 659.10 (654.61–699.99) |
| Custody preparation | 8.98 (8.77–9.39) | 9.38 (9.29–10.07) |
| First durable page | 4.47 (4.46–5.64) | 4.70 (4.33–4.77) |
| Fault injection withdrawal after page load | 0.053 (0.050–0.056) | 0.053 (0.051–0.054) |
| SQLite writer lock yields | 0.197 (0.186–0.201) | 0.199 (0.193–0.207) |
| Child exit before commit and checkpoint check | 29.64 (29.33–29.93) | 28.81 (28.65–30.48) |
| Child exit immediately after commit and checkpoint check | 30.64 (29.34–31.74) | 28.72 (28.04–30.40) |
| Reopen and replay committed but unacknowledged page | 0.728 (0.656–0.934) | 0.726 (0.694–0.848) |
| Resume through backlog completion, including reopen and replay | 74.77 (74.18–89.13) | 46.55 (46.04–49.77) |
| All strict reviews | 27.60 (27.33–28.47), 159 reviews | 1.24 (1.23–1.32), 3 reviews |
| Sum of timed stages, counting reopen and fault recovery once | **851.77 (833.05–944.72)** | **781.19 (774.97–826.28)** |

All ten trials reached the exact 1,250-observation checkpoint. The interrupted second page left position 17 before commit and position 33 after commit. Replay returned the 16 committed observations and appended none. The two overlap lookups each took at most 0.39 ms. Peak main-process RSS was at most 81.8 and 73.8 MiB respectively. The largest measured WAL immediately before close was 4,379,592 and 4,367,232 bytes. The final stores were at most 3,948,544 and 3,035,136 bytes. Git decompression of existing packed objects and process launches are included. Upstream transfers, external archive expansion, SQL journal/publication work, fixture construction, process startup and independent foreground processing are outside the timed sum. Acquisition accounted for most of this workload’s measured wall time. Reuse improved downstream work, but the two mixes use the same three retained real observations. These timings do not estimate project-wide throughput.

The [ten mixed samples](receipt-native-pipeline-measurements.jsonl#L46) have SHA-256 `0b24648f30abba427cc61ac4ceb7718a60c0cbc5fbccdc2d89db505046d11906`. A separate five-run diagnostic on the opt-in A282504 complete-proof acquisition before the final fast-reject reorder took 303 ms median end to end, including 75 ms for the complete-proof-specific step. That path is outside the mixed diagnostic above.

To reproduce, use the existing retained checkout and repository-first projection directory, then run each mode through the same sandbox:

```sh
export LTS_RETAINED_GIT=/path/to/retained/open-math-agents
export LTS_RETAINED_REPOSITORY_EVIDENCE=/path/to/docs/recognition-repository-first
sandbox-exec -p '(version 1) (allow default) (deny network*)' \
  node scripts/recognition-integration/measure-deferred.mjs --strict-review --retained
sandbox-exec -p '(version 1) (allow default) (deny network*)' \
  node scripts/recognition-integration/measure-deferred.mjs --strict-review --retained --reuse
```

The measured host exposed the same filesystem device for scratch source and sink. No independent foreground overlap observer, authorized CPU/RSS/I/O and connection isolation, or existing capacity grant covers the qualifying workload. The exact local replay and sub-second timed runs establish useful recovery progress under fixture conditions. AC-02 still requires all six frozen profiles, 11 valid pairs per profile, the original throughput and tail margins, and the independent surprise-overlap screen. Running a third contested shared-host comparison would not address its missing controls.

## Historical backlog and custody

The sealed cohort has 20 publications and ten selected observations across nine dossiers, with 12 manifest pins including supporting context. It remains rate-free and closed for intake. The current isolated historical fixture permission supplies no authority to read other material, advance an effective historical watermark, adjudicate or settle actual work. [Sealed scope and preflight](../recognition-historical-preflight.md)

| Evidence at risk | Retained evidence and deadline boundary |
| --- | --- |
| Ordinary checker verdicts | Pinned `check-proof.yml` uploads `verdict` without an explicit retention value. The retained metadata snapshot lists ordinary artifact `15269691239` with expiry `2027-02-26T15:34:55Z`. This is one artifact’s observed deadline. Obtain each artifact’s effective expiry and verify its exact bytes and custody. Neither a Git landing nor an accepted PR establishes the missing verdict. |
| Batch evidence | Pinned `batch-check.yml` sets seven days on the census and enumerated verdict shard uploads, and one day on `shard-0-provisional`. The retained `bv-0` metadata for artifact `15997316262` lists expiry `2026-12-13T16:15:10Z`. Verify artifact-level expiry and distinguish provisional evidence from final verdicts. The retained inventory also has the #176299 case with six accepted paths from eight changes. Whole-run membership and all applicable deadlines remain incomplete. |
| Git publications, research and direct receipts | The sealed windows preserve exact first-parent members. The historical archive reports 19 retained second-parent evidence matches and 14 static dependency joins. Selected issue/dossier and receipt bytes are also retained. Ref reachability, deleted or edited issue revisions, queued receipts and cross-source coverage lack a verified common retention floor. |
| Accounting, identity and external sources | Existing copies contain useful case context, with no common-cut SQL/KV/D1 accounting state, full beneficiary evidence, private consent ledger or verified Wiki custody. Earlier data does not establish an unpaid award or justify expanding historical intake. |

The named deadlines are read back from `c5c1fc280:docs/recognition-repository-first/deploy-metadata.json` and `c5c1fc280:docs/recognition-repository-first/artifact-shape.json`. The broader inventory is in `c5c1fc280:docs/recognition-qualification/historical.md`.

Treat evidence preservation and evaluation as separately budgeted operations. From an independently authorized retained export, capture the immutable source coordinate, exact digest, generation, membership, access scope and effective expiry. A digest or metadata entry cannot substitute for missing bytes needed to reverify a result. Plan preservation against `expiry − safety margin` using owner-approved storage, with original restricted access and per-source verified watermarks. Reuse an existing retained immutable blob by verified digest when scope and custody permit. Preserve source-specific provenance and manifest references even when content bytes match. A known gap, conflict or expiry stops the affected cursor and remains visible as unresolved. Never infer a clean interval or trigger a replacement verification run. Historical evidence known to expire before approved bandwidth or authority is available remains a reported loss risk. This provides no authority to copy upstream evidence.

### Offline starvation model

Let one window’s finite grant provide `g` evidence-operation units after opening and shutdown overhead, retries, source copies, and required storage/connection reservations. Let `p` be the units needed to clear ready prospective work. Under strict priority the most a separately authorized historical lane can receive is `max(0, g − p)`, further limited by its own permit and throttle. Within each lane, distinguish custody bytes, verification units and decisions. One delivery is not a fixed work unit across file sizes and evidence categories.

In a synthetic model with 1,000 historical units already waiting and no new historical arrivals, a service grant of 100 units and prospective demand of 100 units every window keeps that historical backlog at 1,000 forever, even as every prospective window completes. If prospective work consumes 80 units and a separate history grant allows 20, the backlog takes 50 such windows to clear. If three windows have no usable capacity, elapsed time increases and the original source expiry does not move. An average surplus provides no per-source deadline guarantee when grant gaps are unbounded. Historical progress requires both enough granted residual capacity over time and enough granted preservation capacity before individual evidence expires. An indefinitely parked lane, unbounded oldest age or sustained net backlog growth fails the intended useful-progress requirement.

Before qualification, report grant and pause duration, prospective and historical distinct arrivals and completions, raw bytes and resource units, backlog and oldest custody and decision age, retry attempts, retained/future expiry dates, and missing ranges. Account for retained unique compressed bytes, temporary expanded bytes, append-only observation/decision growth, journal and WAL peaks, checkpoints, copies/backups and restore rehearsal. Size from measured per-source input and retry distributions and approved retention periods. The available fixture evidence supplies neither hosted arrival rates nor those distributions.

## Capacity and authority for finite execution

Finite invocations are plausible against already-retained, read-only inputs and a durable checkpoint. Feasibility at project traffic remains unestablished. A viable existing execution opportunity needs an owner grant that covers source acquisition and custody preparation, processor and child CPU/group RSS, storage and write I/O, source request and byte allowance, and database connection, statement and transaction limits. It needs a separately observed foreground overlap clock, prompt withdrawal, and a tested upper bound on the largest uninterruptible operation. Permit expiry during a lock wait or commit requires a proven transaction outcome and exact recovery. A process-local pause, CPU sample target, separate fixture volume, quiet signal, idle connection or cron registration does not reserve those resources.

Earlier readback found GitHub-hosted workflow execution and an optional durable publisher inside the merger job. Upstream repo and org self-hosted inventory reads were denied. The accessible fork showed no registered self-hosted runner, and provider dashboards required sign-in. These are historical observations from `c5c1fc280:docs/recognition-repository-first/infrastructure.md`. No authority establishes spare existing quota, no-cost execution, isolated test roles, bounded external egress, storage headroom, durable backups/restore, or an owner-operated capacity controller. Existing merger reserve, Cloudflare and database allocations remain incumbent resources. No current hosted resources were requested or probed.

**Decision.** Keep hosted processing on hold. Reconsider an isolated qualification only after the local comparison demonstrates material total work elimination with correct cut/replay semantics and bounds outside and inside the permit, and after owners document an existing spend-neutral reservation, custody and withdrawal authority, all resource ceilings, and a separately gated history budget that can beat retention deadlines. Run the exact frozen foreground protocol only within that approved scope. Historical intake, publication and cross-writer issuance clearance remain separate gates. [Release dependencies](acceptance.md)

## Independent cut and replay review

The focused SQLite cut and transfer suite passed all 20 tests under operating-system network denial with the supplied independent oracle. A separate disposable SQLite reproduction captured one exact-comparison peer before its source was trusted and another under full trust. After re-opening with both sources trusted, the result matched a fresh full-trust capture and both conflicting targets were held. The same reproduction with a corrupted signature on the competing cross-target observation preserved the valid work’s hypothetical outcome. Additional signed reducer probes verified that an authenticated unresolved peer or contrary accounting scope holds the affected result, and that equivalent prior recognition preserves a separate immutable-evidence conflict. [Cut regressions](../../tests/recognition-final-cut-oracle.test.mjs) · [Transfer controls](../../tests/recognition-implementation-transfer.test.mjs)

Local completeness means every configured manifest has a completed checkpoint. Verify independently any cross-generation continuity, effective chronology and completeness of the authoritative source. Durable capture receipts and replay preserve observations. The cut review computes a fresh read-side disposition from those receipts and the supplied signed effect mapping. Two different signed mappings can produce a different number of hypothetical pools for the same facts where their comparable inputs differ. The fixture proves invariance for the same mapping and evidence across delivery orders. An operational mapping needs published effect derivation, verified current authority and preserved decision lineage before it could support reconciliation or accounting.

The receipt indexes avoid revisiting duplicate delivery pairs when looking for immutable conflicts. Synchronous index walks for distinct source coordinates and SQLite open, lock and commit work still need a separately demonstrated maximum indivisible cost. Local fact and peer limits are evidence-processing limits. Host resource caps, reservation expiry and the old one-commit guard require their own qualification.
