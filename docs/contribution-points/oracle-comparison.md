# Independent accounting oracle comparison

The supplied oracle ran offline and passed 73 declarative fixtures, 28 ordered schedules and 32 arithmetic checks. Those are reference-model checks. The separate candidate comparison started fresh PostgreSQL 16.16 clusters on private Unix sockets and exercised the real E02 evaluator, valuation and authorization roles, shadow journal, outbox, projection and publication. All amounts in this comparison are synthetic hypothetical integer hundredths.

## Candidate results

Of 39 supplied fixtures executed against the candidate, 38 matched the oracle on all compared fields. All 39 matched on movement count, closing balance and the compared journal fields. Sixteen exercised direct scoring and writer semantics. Twenty-three translated an oracle custody, identity, accounting or transport control to an available candidate input, so those results qualify only the supported boundary. The 34 remaining cases were not included in that count. The candidate stores policy digest and revision. It has no durable oracle `anchor` or independent effect-scope field. The adapter checks the recorded candidate policy and reads actual PostgreSQL journal rows and publication totals. It makes no claim to a full-schema match with the supplied comparator. It reads no expected-output artifact before candidate execution.

The ordinary, batch and receipt fixture used separate signed benchmark observations with the same verified work. The candidate retained one 300-unit movement and returned `movement_conflict` for subsequent observations. The oracle returned `duplicate_effect`. This preserves accounting conservation while leaving an important distinction unresolved for contributor explanations and auditable duplicate attribution. An exact unchanged valuation digest can be identified in the candidate journal. An equivalent effect with different evidence bytes requires an explicit canonical equivalence link.

| Cumulative improvement probe | Disposable candidate | Independent reference |
| --- | --- | --- |
| A verified 6,000→4,800→3,600 CPU-second improvement sequence on one target with one shared work key | The first 300-unit movement persists. The next 300-unit valuation receives `movement_conflict`. | Two verified effect scopes yield 600 units in total. |
| The same sequence with trusted separate canonical keys for the two effects | Two movements total 600 units, and the original movement is byte-for-byte unchanged in the exported journal. | Two distinct effects total 600 units. |
| The exact first measurement and artifact pair supplied again under an incorrect new canonical key | Two movements total 600 units. | One effect totals 300 units. |

The cumulative probe shows both under-recognition and possible duplicate recognition if the authority over effect identity is misconfigured. Requiring a fresh identifier alone cannot distinguish the cases. A durable, authenticated effect scope should bind exact proof or benchmark baseline and candidate, canonical target, purpose, relevant provenance and equivalence lineage. For dependent improvements, establish the last recognized baseline and evaluate the new material delta. A correction targets the existing effect and preserves its journal history. Distinct supported improvements need separate recognition without disturbing prior entitlements. Choosing the identity or changing an amount must remain unavailable to ordinary operators.

A forced two-session retry used a real uncommitted writer and verified the concurrent session waiting on its advisory lock. After the first commit, the second acknowledged exact replay of the same movement. When distinct same-predecessor correction valuations and authorizations were staged concurrently, both applications returned `competing_valuations`; the opening movement persisted. The oracle's sequential model permits exactly one correction to win. The shadow implementation conservatively holds contradictory evidence rather than selecting a winner by request order. An independently evidenced resolution can later admit one exact successor in the supported cases.

A separate SQL-only probe of H03 used the oracle’s deliberately fictional second revision. PostgreSQL preserved the old 300-unit movement, blocked a repeat of that effect under the new revision, and recorded 350 units for distinct work. The single-policy publisher correctly refused to renew a combined cut and continued returning the previous 300-unit cut while fresh. This shows append-only revision preservation in the local journal and identifies mixed-policy publication as unsupported. It does not establish trusted event-time policy selection or candidate evaluator support for the fictional rate.

The rollback fixture explicitly rolled back after the real SQL application and retried. The lost acknowledgement fixture discarded the local bridge response after the real transaction committed and then replayed it. The tests used the actual role-separated Unix-socket cluster. The adapter supplied simulated identity, overlap and coverage assertions only in designated cases, as allowed by the oracle’s trusted fixture environment. Its account matches establish effects of those assertions but provide no proof of historical identity resolution, route-complete cross-writer exclusivity, or production trust.

## Strict semantic alias qualification

The compatibility writer still reports an unresolved collision for independently signed ordinary, batch and receipt evidence with different result digests. It lacks an independently bound effect witness. Treating every such collision as a duplicate would silently equate different amounts, ownership or overlaps.

The strict path recomputes the named E02 effect from the exact authenticated release transition. The final writer requires that transition and its accounting scope on the independent frontier. It reports `duplicate_effect` only for the same uncorrected original, verified comparison, scope, policy, amount and shares. Receipt bytes may differ. Different bands or beneficiaries still report a conflict. Corrections cannot turn a later posting into a second original. The journal and outbox remain unchanged on either outcome.

The separate strict run executes the original D03 positive case and D06/D06b negative controls on installed PostgreSQL. All three match the independent outcomes, exact committed movement, allocations, posting deltas and closing balance. D03 records one 300-unit movement and returns `duplicate_effect` for both aliases. In each negative control the first movement stands and the altered decision returns `movement_conflict`. The compatibility comparison still reports 38 of 39 across all tracked fields. The 34 cases outside the candidate mapping do not participate in either result.

## Reproduction

Run with the supplied package and an installed PostgreSQL 16 `bin` directory. Python and Node are required. The output contains each exercised case’s candidate transport status, normalized status, accounting rows and mismatches, plus the separate synthetic policy and cumulative probes.

```sh
python3 -B tests/test_recognition_oracle_alignment.py \
  --oracle "$ORACLE_DIR" --postgres "$POSTGRES16_BIN" --output candidate-projected.json
# Run only the installed strict-path D03/D06/D06b comparison.
python3 -B tests/test_recognition_oracle_alignment.py \
  --oracle "$ORACLE_DIR" --postgres "$POSTGRES16_BIN" --strict-alias-only
```

The output includes SHA-256 digests for `fixtures.json`, `accounting_oracle.py` and `run_fixtures.py`, plus `not_run` for omitted probes. The supplied `fixtures.json` digest is `90563ac810a1de9388f9c07188b563bcf4d7460b241b16267db935c4ac69cea7`. Run `python3 -B run_fixtures.py` from the independent package to reproduce its separate reference checks. Use the generated common-fields comparison to assess this candidate. The original validator expects full-schema data unavailable in the current writer. Oracle cases outside the demonstrated scope include both shared-purpose fencing and multi-purpose scoring, fully reversible accounting, event-time policy selection, clock and source revocation not represented on the scorer wire, historical custody and independent restore checkpoints and forks. There was no live access, settlement, mathematical rechecking, external network traffic or production role test.
