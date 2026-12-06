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
