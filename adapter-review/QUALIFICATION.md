# Adapter V2 qualification and measurements

The original private V2 qualification covered offline replay and local shadow readiness. A fresh GPT-6.2 Astra reviewer at xhigh rebuilt the sealed genuine packets, exercised the ordinary command-line reader in disposable SQLite stores, compared retained V1 state, and interrupted actual Python processes. Implementation used GPT-6.2 Sol with high reasoning on the native adapter and custody lanes. Peak allocation was four concurrent slots including the coordinator. The executable reader, decoders, and store in this package match the reviewed files byte for byte.

## Original private findings

- Rebuilt packets matched their reviewed bytes. The local index contained 130 events, split into 94 Mathematics, 15 Physics, and 21 Biology, with 46 artifact digests and three checkpoints. Reverse arrival order reproduced the same logical index. Exact retry inserted zero and left database bytes identical.
- The private reviewer verified seven public source files by byte length, SHA-256 and Git blob, plus 14 line-span hashes and nine representative event references. Separate native checks used original Mathematics and Biology administrative verdict archives and a synthetic Physics maintainer row. The original Biology archive passed prior digest, member digest, CRC, and owner-only custody checks. It supported the reported machine disposition at the matched head. The accepted bundle, exact checked context, scientific review, and trusted decision remained unresolved.
- Three overlapping process imports inserted 130 total. Exit inside the first event transaction left zero events and checkpoints. Exit after the first event commit left 94 events with zero checkpoints. Retry inserted 36, supplied the missing checkpoint, and reconciled. A damaged Physics packet stopped full-manifest preflight before database creation. Both healthy lanes could import separately, and restoring Physics completed reconciliation.
- Review detected altered event content, programme and filing fields, review status, artifact index, extra and missing checkpoints, and loss of database identity. Wrong manifest digests were rejected before database creation. An unrelated local database kept its original bytes. Discarding the review index and rebuilding produced the same logical tables from unchanged originals.
- The private packet builder rejected a mismatched Mathematics member, Biology archive digest, and Physics register blob. Genuine inputs and native archive link validation remain in their original private custody.

## Original local performance

| Run | Events | Ingest wall | CPU | Peak RSS | Database bytes | Encoded payload bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Implementation, genuine | 130 | 4.92 ms | 4.32 ms | 25,739,264 | 249,856 | 81,931 |
| Independent, genuine | 130 | 5.34 ms | 4.52 ms | 27,738,112 | 249,856 | 81,931 |
| Implementation, replicated | 10,000 | 205.48 ms | 183.55 ms | 87,162,880 | 18,567,168 | 6,422,800 |
| Independent, replicated | 10,000 | 219.32 ms | 192.53 ms | 88,965,120 | 18,567,168 | 6,422,800 |

The independent trial used Python 3.14.3 and SQLite 3.51.2. Ingest includes digesting, decoding, and local SQLite writes. Retry and reconciliation were measured separately. Both workloads had zero retry inserts. The replicated workload uses namespaced genuine event shapes with repeated artifact identities. The precise sealed genuine V2 packets and manifest occupied 82,620 bytes. The table reports the size of the encoded benchmark payload, a one-copy uncompressed transfer budget. Direct network transfer, packet construction, polling, archive acquisition, checker execution, producer latency, concurrent RSS, and shared-system interference remain unmeasured. [Original implementation measurements](ORIGINAL-MEASUREMENT.json) · [Original independent measurements](INDEPENDENT-MEASUREMENT.json)

## Portable synthetic replay

The supplied tests rebuild and replay 11 fictional events across all three programmes with two unique artifact digests and three checkpoints. They cover native claim ceilings, schema and source-pin rejection, a wrong manifest, an unrelated database, exact retry, out-of-order and overlapping process imports, both crash boundaries, packet failure isolation, derived state corruption, and rebuilding a disposable index. Child processes reject socket and process-launch calls and confine write-capable Python and SQLite opens to scratch. The portable suite exercises the same reader and durability mechanisms on synthetic inputs. Genuine evidence linkage and historical reproduction remain within the original qualification.
