# Strict E02 shadow writer

The disposable recognition bridge now uses the existing PostgreSQL journal, projection, independent reconciliation and reader with additive migration 038. Older local fixtures use their original unqualified 029–037 setup. The strict migration rejects a database that already contains authorizations or movements, so it cannot silently adopt unqualified shadow history.

## Write boundary

The effect verifier checks the signed custody frontier, ordered comparable releases, per-edge accounting scopes and exact scorer and accounting receipts before submitting a binding. The fixture launcher installs the verified frontier through the separately privileged shadow custodian. The frontier carries the exact sealed policy, workload, toolchain and protocol. A semantic binder cannot change that context or activate another frontier. Rotating the frontier cannot reactivate a retired digest or move an old exact accounting receipt to the new frontier.

The independently privileged `lts_automated_points_semantic` binder checks the exact stored valuation bytes by digest and binds the externally verified source and identity digests, the comparison identity and the clear accounting receipt. PostgreSQL independently recomputes the canonical work ID from the five ordered comparison digests, the scorer evidence digest from the source and ownership inputs, and the canonical accounting digest from issuer, exact valuation, evidence, work, policy, purpose and scope. The accounting role cannot register a semantic binding. An unbound, mismatched or stale grant fails closed, and the final movement trigger checks the current frontier again after lock waits. Exact movement replays preserve acknowledgements without another posting.

The original entitlement uses the ordered released artifact transition as an additional strict uniqueness guard. A second contextual work ID for the exact same baseline and candidate cannot append an original even after a new context is approved. A→B and B→C can each qualify. The guard preserves one immutable source movement for a transition and directs supported corrections to its existing canonical work and movement lineage. It is conservative where different workloads might demonstrate additional real value for the same pair. First successful reservation across separately approved frontiers establishes local conflict protection. Establishing eligibility under contradictory contexts still requires the separate deterministic receipt cut and independently verified comparisons.

The SQL binder checks digests and context. Cryptographic signatures, source custody, adjacency and authoritative accounting scope are verified at the application boundary under explicitly trusted authorities. This is a private Unix-socket cluster controlled by the local launcher. Hosted role separation, production credentials, trusted clock and revocation distribution, and route-complete cross-writer exclusivity remain separate gates. The ordered artifact check does not establish semantic equivalence of rewritten proofs or across different pairs. The current native cut remains single-policy. Any mixed-policy cut or field change needs separate reconciliation. No operation authorizes earned points.

## Verification

- Reconciled two adjacent 3.00 hypothetical effects. One joint award split 1.50 and 1.50. The next movement carried a separate award. An exact alias created no additional movement. An append-only correction reassigned the first pool while preserving both earlier entries. The independent oracle matched committed event IDs, amounts, allocations, posting deltas and closing balances. It classifies the alias as a duplicate effect, while the strict writer preserves the existing movement-conflict response.
- Rejected malformed work, accounting scope and issuer, source identity and frontier inputs. Role checks prevented the accounting role from binding and the semantic binder from changing custody. The gate withheld an authorized runner after it waited for a concurrently committed frontier rotation, leaving zero movements or outbox events for that attempt.
- Rejected an alternate workload under the current frontier. An authorized new context for the same exact artifacts still could not create a second original. A strict installation over an older unqualified movement rolled back and preserved the old fixture journal.
- The existing 12 PostgreSQL accounting regressions remain available in the older fixture mode. They keep independent evidence about the limited 029/030 overlap guard. The prior 39-case oracle comparison remains the broader baseline. [Prior accounting comparison](oracle-comparison.md)

```sh
LTS_ACCOUNTING_ORACLE_DIR="$ORACLE_DIR" CPV1_PG_BINDIR="$POSTGRES16_BIN" \
  python3 -B tests/test_recognition_semantic_writer.py -v
```
