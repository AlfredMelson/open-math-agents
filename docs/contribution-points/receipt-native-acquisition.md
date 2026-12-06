# Receipt-native repository acquisition qualification

The adapter eliminated repeated JSONL decoding and reduced the full Git witness from 14 to 11 child launches on the retained-style fixture. The high-reuse gain held in all five pairs. The small unique cumulative workload remained slower after the shared workload. These results cover isolated acquisition and adaptation with network denied. They supply no AC-02 foreground qualification or receipt-source activation approval.

## Reproduce

Run from the repository root with Node 22.18.0 or a compatible version. The baseline uses exact source from `ffe9f2939fbf0b8b7ad8d763567e9289ba4bbc58`. The candidate command uses this worktree. The diagnostic only opens a disposable synthetic Git repository for its fixture, plus the local commit object containing the baseline adapter. It uses no existing checkout content or mathematical checker for the timed arms.

```sh
sandbox-exec -p '(version 1) (allow default) (deny network*)' \
  node scripts/recognition-integration/measure-repository-evidence.mjs --baseline
sandbox-exec -p '(version 1) (allow default) (deny network*)' \
  node scripts/recognition-integration/measure-repository-evidence.mjs
```

Five final pairs alternated arm order. Each invocation used a fresh Node process, new deterministic fixture and an unflushed OS filesystem cache. Fixture setup and separately reported differential checks were outside the timed arms. Node CPU excludes Git child CPU. Git elapsed time includes startup and object/history reads. Git stdout bytes measure transferred output only. Peak RSS is for the Node process and stays cumulative across an invocation. [Paired measurement records](receipt-native-acquisition-measurements.jsonl)

| Workload per invocation | Baseline → candidate median wall ms | Baseline → candidate median Node CPU ms | Paired median wall change | Operation counts, baseline → candidate |
| --- | ---: | ---: | ---: | --- |
| One head-only Git witness | 16.772 → 16.656 | 1.762 → 1.779 | +0.65% | 3 → 3 Git children, 3 → 3 hashes |
| One publication and checked-merge Git witness | 72.860 → 58.048 | 4.124 → 3.074 | −20.27% | 14 → 11 Git children, 12 → 6 hashes |
| 20 repeated publication and checked-merge witnesses | 1445.909 → 1159.104 | 66.431 → 54.807 | −19.84% | 280 → 220 Git children, 240 → 120 hashes |
| One small cold verdict member | 0.927 → 0.958 | 1.576 → 1.657 | +2.53% | 1 → 1 hash, 1 → 1 JSON parse |
| One 4,096-row cold verdict member | 2.396 → 2.076 | 3.453 → 2.459 | −13.40% | 1 → 1 hash, 4,096 → 4,096 JSON parses |
| 80 distinct PR lookups sharing that raw member | 138.348 → 22.087 | 153.144 → 24.421 | −84.04% | 80 → 80 hashes, 327,680 → 4,096 JSON parses |
| 20 unique cumulative versions after the shared workload | 3.468 → 3.901 | 3.482 → 7.138 | +12.73% | 20 → 20 hashes, 8,160 → 8,160 JSON parses |

The 4,096-row fixture is 797,613 bytes, SHA-256 `bd6a052d89df0258571f6128add5ecd06f652d3a9a5eaa7e7e9e9577ab84bc94`. On the 80-lookup workload, decoding dropped from 63,809,040 to 797,613 bytes. Paired wall reduction ranged from 83.67% to 84.05%. At the end of that stage, median process peak RSS was 115,136 → 62,672 KiB. The no-reuse arm decoded the same 1,580,880 bytes in both implementations. Its wall regression persisted across the five pairs at +5.05% through +17.49% and Node CPU rose 3.656 ms in the median. Allocation, JIT and collection state from earlier workloads can affect these short sections. The data do not establish which one caused the difference. Git median paired wall improvement for 20 witnesses ranged from 14.32% to 21.31%. Candidate blob batch framing increased Git stdout from 15,240 to 16,200 bytes in that arm.

An optional in-process retained-member handoff snapshots and hashes once. In the 80-lookup token diagnostic, retention took median 0.342 ms wall and 0.340 ms Node CPU. After intervening unique members evicted the shared index, lookups took 2.746 ms wall and 5.919 ms Node CPU, with one full parse and no repeated hashes. No token survives serialization or process exit. The raw path retains its per-call content verification even when no further parse is needed.

## Trust, bounded work and differential checks

- The index keys exact authenticated member digests. Every observation still verifies the independently pinned workflow run, artifact list, archive and member digest, and exact declared record count. Result validation binds exact PR, head, checked merge, mathematical scope and event time. Duplicate enumeration through a different archive does not erase its provenance. Retained position counts nonblank records, preserving contradictions and malformed-member behavior. Blank records do not become rows.
- Cold raw members keep only a fingerprint. Repeat use or an explicit retained handoff can build the all-PR index. The index retains only used fields across at most 16 entries, 16,384 rows and 2 MiB of charged source bytes. Those are logical cache limits, not RSS limits. The per-member limit stays 1 MiB and 8,192 records. For synchronous raw lookup, a fixed ordinary backing view is borrowed and never retained. Shared backing and explicit retention use a private copy. Callers must bound the number and lifetime of opaque tokens they retain. An evicted token can rebuild its index from the private snapshot; it still has to match an independently pinned source on every use.
- Git bulk reads take only unique OIDs already obtained from exact `100644` paths. Check every batch type, expected OID, byte count and separator, then independently verify Git SHA-1 and materialize SHA-256 content identities. The prior 5 MiB output and five-second timeout apply per child. One overflow falls back to separately bounded reads for individually valid objects. A witness can request up to 19 distinct blobs. Aggregate work across Git commands and across many witnesses has no single hard deadline here. First-parent enumeration and the ancestor fallback remain unchanged. The differential tests exercise the inclusive 4,096th commit and ancestor classification at the 4,097th.
- The synthetic profile compared one complete Git witness and all 102 adapted outputs byte-for-structure against the pinned reference. The focused tests additionally cover unapproved/mutated input, cloned and evicted retained handles, duplicate run and archive observations, exact checked-merge mismatch, contradictions, nonblank row identities, record and byte limits, executable mode rejection and large individually admissible blobs. A separate local comparison matched exact Git witness and adapter output for the retained public PRs #19919, #25875 and #34263. The first retains unresolved verification and a verified publication. Both proof publications retain their accepted verdicts.
- This adapter receives uncompressed member bytes. Archive acquisition/decompression and raw custody preparation outside the processor permit are separate workloads. Its earlier projection decoder still uses recursive sealing after at most 2 MiB of JSON and lacks a separate nested-depth admission limit. A deep input can fail during recursive sealing. No cache or child limit here establishes host-level isolation, a whole-page budget, a cold no-reuse improvement, or an end-to-end benefit for every source mix.


## Shared retained Git history against `dd050465c`

Profiling the mixed retained workload identified history traversal as the largest avoidable operation. Two landings outside the existing 4,096-commit window each paid for a full ancestor lookup while all three landings independently walked the same first-parent history. The batch acquisition now shares a bounded ancestry lookup within one checkout, input batch and exact main anchor. When at least two distinct requested landings miss the short window, one bounded continuation can establish a positive ancestor match for each. Only landings inside the original 4,096-commit window receive the existing `first_parent` classification. The full Git ancestry lookup still decides cases outside the shared window or on other branches. No state persists across calls.

Five fresh-process pairs per mix alternated baseline and candidate order under network denial. The baseline was extracted from `dd050465cfcf632a0981f609106701d896f8e081`. The candidate used the same archive with only the acquisition adapter and mixed benchmark caller overlaid. The OS filesystem cache was left intact. Both arms read the same 640,005 pinned projection bytes, processed 1,250 observations and exercised the same custody, storage, overlap, interruption and replay checks. Three input observations were retained public evidence and the remaining workload was synthetic.

| Metric | Unique baseline → candidate | Reused baseline → candidate |
| --- | ---: | ---: |
| Retained acquisition median | 663.39 → 371.56 ms | 659.28 → 366.90 ms |
| Paired acquisition wall change, median (range) | −43.78% (−53.36% to −40.60%) | −44.34% (−47.02% to −43.34%) |
| All timed stages median | 871.82 → 566.91 ms | 798.53 → 508.98 ms |
| Acquisition parent Node CPU median | 35.08 → 41.79 ms | 35.69 → 40.91 ms |
| Peak main Node RSS median | 81.77 → 83.17 MiB | 72.98 → 73.81 MiB |

The positive two-ancestor shortcut eliminated both full history walks for this retained mix. It preserves receipt verification, exact tree modes, separately rehashed blobs and independent source digests. The transfer-to-downstream ancestor lookup, individual tree reads, archive ingestion upstream of retained bytes and SQL publication remain separate costs. Twenty trials passed. A separate exact differential matched all three Git witnesses, all three normalized repository records, all four derived transfer/proof observations and the five-observation custody digest `2e2787829a84d346b7567120a891a88fd5c511f9e982391c88e66dcc80b5e079`. Regression controls preserved the 4,096/4,097 distinction, off-chain ancestry, unrelated candidate holds, output order, repository isolation and the 64-request batch cap. [Retained measurement records](receipt-native-pipeline-measurements.jsonl#L56)

Reproduce with the [existing retained-environment commands](receipt-native-operations.md#mixed-retained-evidence-diagnostic). To isolate the change, extract the baseline using `git archive dd050465c -- lib/recognition scripts/recognition-integration scripts/recognition-automated tools/prooflen.py` into a temporary directory, copy that directory, then overlay the candidate versions of `lib/recognition/implementation/repository-evidence.mjs` and `scripts/recognition-integration/measure-deferred.mjs` in the copy. The twenty recorded JSONL rows have SHA-256 `b763dda2de7f4e7f357708c58a9848594792428a27cd9ff6dac97a2dbeac401d`.

AC-02 still requires the independent foreground reservation, isolation budgets, six-profile threshold checks and surprise-overlap screen. These samples cover one retained workload shape with substantial shared history.
