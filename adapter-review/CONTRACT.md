# Proposed shared contribution evidence contract

Use one compact versioned envelope per immutable submission member, append-only observations for verification and review, and independently adjudicated effect records. Reuse existing identifiers and trusted writes.

| Record | Shared required fields when available | Rules |
| --- | --- | --- |
| Filing | Programme, repository, stable submission ID, member path, revision, receipt sequence or PR event identity, original timestamp, source authority, timestamp precision, first observed time, superseded revision | Preserve original receipt and PR opening separately from first exact revision, acceptance and landing. A later member cannot inherit the PR opening time as its exact filing priority. |
| Artifact | Exact Git commit, tree or immutable bundle digest, content SHA-256, Git blob where present, canonical artifact manifest, submitted head and checked snapshot | Commit to paths, bytes and contract revision. For multi-file evidence use one checked-bundle manifest with per-member digests. Share artifacts by content identity. |
| Attempt | Attempt ID, filing/member reference, consumed bytes and context, contract ID and revision, producer and checker version, dependency manifest digest, machine outcome, reason code, claim ceiling, timestamps, artifact digest and custody pointer | Separate compile, checked proof, verified bound, reproducibility, fault, timeout, rejection, skipped and unknown. Store human acceptance separately. Use producer, run and attempt number with member context as the idempotent key. |
| Human evidence | Attestation ID, reviewer identity and role, authority and independence, exact referenced record, scope, decision, source, timestamp, corrections and disputes | Distinguish statement fidelity, review of numerical guarantees and accepted publication outcome. Record authorship, collaboration and allocation as separate scoped evidence. |
| Relations and benefit | Typed parent or dependency references, reuse and source-credit references, comparator, earlier claims and chronology, effect and beneficiary-role evidence refs, adjudication state | Reuse requires identity and a verified additional consumer benefit before any distinct effect. Compare same guarantees with assumptions and uncertainty recorded. Retain alternatives, duplicate decisions and disagreements. |
| Custody | Original locator and digest, captured time, observed expiry, access class, archival state and replacement pointers | Distinguish unknown, not captured, expired, inaccessible, not applicable and disputed. Preserve actual scoped records when later replay depends on them. Restricted contents stay in authorized custody. |

Preserve separate as-known and retrospective decisions. A fresh exact check can clear a validity gap under its own timestamp without granting original priority or supplying an original terminal. PR text and program output are untrusted claims. Authenticated checks may attest only to evidence in scope.

## Discipline extensions

- **Mathematics.** Registered declaration and statement blob, checked polarity, dependency manifest, toolchain and checker contract, guarded target, axiom checks and exact parent or reduction chain. Store fidelity and novelty reviews separately. Preserve signed site intake, PR intake and trusted landings as distinct routes.
- **Physics.** Registered quantity or formal statement and its version, model and domain assumptions, units and conventions, exact reported and independently checked interval endpoints, evidence of reviewed error analysis, and sign-off where required. Keep machine containment and approval of the scientific claim separate.
- **Biology.** Reuse the formal and certified evidence shape with namespaced target identity. Bind the authoritative catalogue and statement revision, consumed evidence bundle and checker outcome. Preserve verified reviewed claim limits and existing custody. Reproducibility does not establish empirical or predictive validity. Future evidence types need separately approved verification and data-governance contracts.

Research evidence, empirical validation and model validation remain scoped extensions subject to applicable contract and policy approval. The evidence contract supplies no score, rate, award, settlement or publication authority.
