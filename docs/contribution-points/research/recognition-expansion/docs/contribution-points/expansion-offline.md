# Contribution Points — independent 52-type expansion candidate

## Scope and pinned source

This is an additive **offline, synthetic-shadow-only** implementation, prepared independently of Codex. It targets the frozen review revision `7b89561ebeec8b0fd1d224c8a0363128371f9de8` of `AlfredMelson/open-math-agents`. It does not modify the seven existing supported/delegated routes, the frozen branch, upstream PR #214190 or any of the stacked drafts. It does not grant authorization or enable settlement.

Source: [unified-routing.json at the frozen revision](https://github.com/AlfredMelson/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/docs/contribution-points/unified-routing.json), Git blob `d954f6b74e896bfbf42f5357a9e416a5a1241f4c`; and [implementation-coverage.json](https://github.com/AlfredMelson/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/docs/contribution-points/implementation-coverage.json). The 45 new route names, evidence families and all 182 required fact-role references were checked against the pinned source: the two ordered lists have the same noncryptographic FNV-1a 64-bit transcription fingerprint `b03801f7be68a149` (not a security seal). The [frozen proof-shortening gate](https://github.com/AlfredMelson/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/.github/workflows/check-proof.yml#L67-L73) requires at least 20 normalized characters and 5%; the new E01 contract preserves that admission floor without treating it as a production award rate.

## Run the implementation

Node 22 or later. No npm installation, database, network, external service, GitHub token or mathematical checker is required. From the package root (or a separate checkout with the additive files applied):

```sh
node --test tests/recognition-expansion.test.mjs
node scripts/recognition-expansion/demo.mjs
```

Executed on Node 22.16.0 in an isolated Linux workspace. **218 tests passed, zero failed, zero skipped.** The demo uses fictional precommitted comparison domains, generated test Ed25519 keys, synthetic exact artifacts, and fictional calibration rates. It produces 45 distinct hypothetical pools on one target (135.00 points), one pool for alternate evidence of the same effect (3.00 points), no amount for conflicting scopes, a 27.30-point synthetic Exceptional case, and zero earned points. These are unit/contract results, not production throughput or valuation evidence. No protected archives were accessed.

## What the code implements

| File | Purpose |
| --- | --- |
| `lib/recognition/expansion/routes.mjs` | Exact 52-category catalogue: seven frozen delegates and 45 new route contracts with category-specific evidence requirements. |
| `lib/recognition/expansion/predicates.mjs` | Typed evidence binding and relationship checks, including source chronology, exact claim/verification binding, formal equivalence, reduction lineage, negative certificates, independent reproduction, restricted custody, task cohorts and programme outcomes. |
| `lib/recognition/expansion/wire.mjs` | Bounded canonical JSON, exact integer facts, role-scoped Ed25519 receipts, active authority and revocation checks. Separate domain namespace; frozen receipt signatures cannot be replayed as expansion receipts. |
| `lib/recognition/expansion/evaluator.mjs` | Pinned policy and comparison registry, matched measurement and strict bound engines, canonical impact units, ordinary and Exceptional arithmetic, stable effect and beneficiary identities, complete-cut overlap adjudication, deterministic allocation and hypothetical-only results. |
| `tests/fixtures/recognition-expansion-fixtures.mjs` | Explicitly fictional authorities and input construction for every new route. |
| `tests/recognition-expansion.test.mjs` | Route-specific positive and negative controls, permutation, identity, scope, accounting, measurement and allocation properties. |
| `scripts/recognition-expansion/demo.mjs` | Small reproducible demonstration; no writes or network. |
| `expansion-coverage.json` (beside this document) | Full 52-type coverage and actual implementation limits. Does not replace the frozen coverage register. |

### Shared engines

| Family | Expanded categories | Narrow supported comparison route |
| --- | --- | --- |
| Mathematical advancement | A05, A07, A09, A10, A11, B02 | Independently verified discharged obligations, strict numeric bound, useful equivalence, distinct method capability, strict extension and sufficient reduction. |
| Knowledge and assurance | A02, B01, D01, D02, D03, D07, D09, F04 | Faithful formalization/specification, bounded search assurance, independent confirmation, corrected fidelity and reliability, representative task success. |
| Research transfer and reuse | B03–B07, C01, C03–C05, C08 | Independently evidenced adoption/decision change, missing obligation, checked strategy, assembly, interface and prior-art/literature/library application. |
| Invalidity and negative results | A08, C06, D04–D06, D08, D10, F02, F03, F05, F08 | Exact counterexample, independently checked impossibility or fully covered bounded search, consequential objection/mismatch/invalidity, reproduced failure, controlled integrity finding and accepted repair. |
| Efficiency and reliability | E01, E03–E06 | Normalized proof length with practical benefit and assurance guardrails, peak memory, dependency cost, reproducible supported-run failures, or unique verified reuse tasks. |
| Project and programme outcomes | F01, F06, F07, F09, F10 | Sourced novel catalogue opportunity, verified tooling/data capability, representative operational cost, documentation/reproduction task success, eligible programme outcomes excluding compensated same-effect activity. |

The 45 new routes share three computation modes: 37 use a canonical verified-outcome set delta, A07 uses a strict numeric bound under a fixed denominator/units/domain, and seven derive attained milestones directly from independently matched before/after measurement series. Typed facts are checked for structure, exact bindings and relationships. A trusted upstream evidence adapter must establish the facts themselves; signatures and digest pointers are not proofs of mathematical truth, originality or substantive value.

### Qualification sequence

1. A separate reviewer pins exact canonical registry/policy bytes, the comparison domain and baseline, potential canonical outcome units, alias normalization, measurement/guardrail protocol if applicable, and an effective policy interval. The approval receipt pins fictional development, calibration, holdout and adversarial cohort digests. The evaluator refuses any mode other than `synthetic-shadow-only` and qualification other than `synthetic-only`.
2. Custody pins the registered domain and exact before-state. An independently verified outcome binds candidate bytes, exact claim, verification evidence and observed source accounts. A separate clock binds the authenticated outcome to its effective ordinal. This code validates one selected policy interval; it does not replace the frozen multi-policy scheduler.
3. Independent comparison binds the exact outcome and frontier, canonical achievement identity, all required fact references, typed category-specific details and attained units. The outcome need not be known in advance. It must fall within the precommitted unit universe. Unknown claims or unvalidated representations remain pending/held. The registry rejects potential newly compensable units shared across domains, known units reintroduced as new, duplicate effect anchors and ambiguous aliases.
4. Unit-delta routes count only newly attained canonical units. Metric routes independently derive eligible milestones from every matched repeat, verify precommitted baseline/sample IDs, exact workload and artifact bindings, absolute and relative thresholds, and mandatory guardrails. The candidate cannot choose the metric or baseline, count its own claimed milestones, or use one favorable repeat. Bound routes require actual directional strengthening and fixed denominator/units. No runtime band/weight/amount field is accepted.
5. The rate comes from the independently pinned contract. The synthetic fixture uses 0.50/3/10/20 ordinary bands at 1/2/3/4 units and an invented Exceptional threshold/rate (5 units, 730 minor units per unit at or above the threshold). These are not recommended production rates. Exceptional arithmetic uses exact integers, with no fixed global policy ceiling and a technical representability hold. There is no preset problem-total ceiling.
6. An independent ownership receipt binds observed source accounts, eligible canonical numeric GitHub beneficiaries and the evidence of complete sole or equal joint ownership. Integer shares use deterministic largest residual allocation; no zero shares, duplicate recipients or manually chosen weights. Unequal ownership is unsupported and must remain held.
7. `prepareAccounting(packet)` supplies a **private** nonpublishable candidate and exact digest for independent accounting attestation. This does not authorize or execute a movement. An accounting receipt binds effect, achievement, exact candidate digest, policy, pinned scope and cut. A separately signed complete-cut receipt fixes exact packet membership, prior normalized compensated effects (including legacy/frozen namespaces), and unresolved effects/achievements. `reviewCompleteCut(packets, cut)` returns a deterministic complete-cut disposition, and only that method can expose hypothetical amounts. It performs no writes.
8. Repeated evidence for one identical semantic/valuation/allocation basis converges on one representative; conflicting subsets, allocations, same achievement under competing scope IDs, overlap with other known compensation or unresolved cut coverage hold affected work. Exact prior compensation becomes duplicate; different prior evidence is not silently equated. Legitimate disjoint effects can coexist on one problem. Authenticated chronology then exact digest selects a display representative only, never individual award eligibility. Restricted evidence details do not enter the hypothetical public record.

The cut's signature proves the supplied cut is bound to the configured authority; it does not independently prove source completeness or historical coverage. Verified baseline, canonical unit granularity, scope/achievement identity and prior legacy compensation still require real independent evidence. The cut custodian must flag plausible unresolved competing effects even when their observations lack required qualification facts. Unknown cross-domain and cross-registry equivalence are not solved by this engine. Distinct signing keys do not by themselves prove organizational independence.

### Evidence wire

This is a new deliberately isolated receipt namespace. `createExpansionEvaluator` accepts pinned `policyBytes`, `registryBytes`, their SHA-256 digests, signed calibration approval, a trusted role/key/validity map, current authority ordinal and expected cut ID. It snapshots configuration and permits no caller-provided rates, scopes or trust grants through a claim packet. Each packet has exactly `frontier`, `outcome`, `clock`, `comparison`, `identity`, and `accounting`. Roles must use distinct authorized Ed25519 keys. The `tests/fixtures/recognition-expansion-fixtures.mjs` file supplies executable schema examples for all 45 categories. No real secret or credential is included.

Review results always have `earned:false` and `issuanceEnabled:false`; pending, held and duplicate results contain `valuation:null`. The work ID is `expanded:` plus the hash of the independently pinned stable anchor; it does not depend on category, target association, receipt, beneficiary or policy revision. The synthetic namespace deliberately does not match the existing strict SQL settlement interface. Never treat its private candidate or complete-cut result as a writer authorization.

### Test evidence and adversarial controls

- 45 positive route fixtures reach complete-cut hypothetical allocation, 45 zero-new-value controls; each of 182 required fact-role removals and 120 typed predicate corruptions is exercised inside the route tests.
- 120 delivery permutations of duplicates, legitimate separate effects and competing scopes converge on identical full records; full 45-effect cut also tested in reverse order.
- 250 allocation combinations across five bands and 1–50 beneficiaries conserve integer hundredths; 50 minor units divided among three canonical recipients produce 17,17,16.
- Exact prior compensation, same effect under another category, frozen/legacy namespace overlap, different beneficiaries, changed rates, missing prior coverage, omitted cut members, reused run IDs, substituted baseline, weakened assurance, incomplete negative searches, expired/revoked/aliased keys, invalid source chronology, false scope and malformed/oversize input all receive explicit controls.
- The synthetic runtime rejects a live mode or noncanonical policy bytes; it has no database, network or writer imports. Test totals are Node test cases, not a count of the internal checks or real evidence samples.

## Limits and integration sequence

This package deliberately stops at an executable **offline valuation and complete-cut review contract**. All 45 previously pending categories have at least one typed executable synthetic candidate pathway, not every possible real-world subroute. No universal mathematical significance, equivalence, originality, negative-result completeness, source fidelity, beneficiary or impact oracle is claimed. Some routes are narrow: A07 covers strictly improved comparable numeric bounds; E03 matched peak memory; D03 requires independently supported differing method/data; F07 a defined operational-cost objective with preserved throughput/tails/failures; F10 a previously adopted programme and independently measured outcome. Generalization beyond those contracts requires additional evidence and calibrated rules. In particular, a signed assertion of comparable units is not a mechanically derived raw-proof assessment. The generic unit-delta thresholds must not be approved for real awards without calibration of the actual unit definitions and adversarial testing.

The frozen code was read through the GitHub connector, but a full local clone was unavailable (network/DNS denied in the isolated runtime). The source is packaged as add-only paths to avoid touching any existing files. `git apply --check` is exercised in a scratch Git repository, not the full frozen checkout. The frozen seven delegates are identified, not re-executed by this separate module.

Before any integration or deployment:

1. Review the 45 contracts and choose independently verifiable evidence adapters and general precommitted comparison domains with the team. No policy adoption or real scoring is implied by this package.
2. Implement/test source adapters deriving each typed fact from already accepted verification and other authorized retained records; establish trusted calibration cohorts, effect equivalence, effective-time policy selection, identity and legacy coverage. Calibrate ordinary and Exceptional rules and test held-out real data under separate approval. Respect custodian-only preservation restrictions.
3. Integrate with the **actual** frozen durable receipt processor, complete-cut evaluator, strict PostgreSQL journal, independent reconciliation and native website reader. The frozen writer recomputes its current E02 and mathematical routes and cannot accept these new candidate wires unchanged. Extend its strict schema and cross-writer protections rather than creating a second production ledger. Update native category/award explanations and the official implementation coverage only after actual integrated qualification.
4. Qualify multi-policy event-time/late-arrival behavior, persistent prior coverage and replay/correction/restore, cross-registry alias handling, real beneficiary and all legacy writer authority. Include original and remaining legitimate obligations, and preserve existing Solution Points until explicit adoption and deterministic independent reconciliation of a replacement.
5. Rerun the full pinned integration suite and existing CI in an approved resource budget. AC-01–AC-12 are unchanged. AC-02 is still failed; the offline demo establishes no hosted capacity or foreground throughput/tail guarantee. No hosted publication, historical intake, new checker run, archive copying, production migration, deployment or issuance is authorized.

**Disposition:** ready for independent code review as a separate additive offline expansion; not ready to merge or activate. The existing frozen review candidate and all approval boundaries remain intact.
