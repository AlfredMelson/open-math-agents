# Contribution processing and historical recognition

The off-path processor consumes custody-approved source pages. It invokes the existing repository evidence adapter, C02/C07 transfer assessment, E01 release classifier and sealed E02 evaluator. It commits observation receipts, work-purpose matching and the source checkpoint together. Exact replay returns the original recorded decisions. The processor has its own disposable SQLite WAL store for decision and checkpoint evidence. Award accounting and publication use their separate interfaces.

## Local review

Use the repository's Node 22 toolchain. The processor uses its built-in SQLite module. The focused tests use disposable fixtures and local Git objects.

```sh
node --test tests/recognition-processing.test.mjs tests/recognition-automated.test.mjs
```

In the integration harness, construct an event with `{ locator, revision, kind: "automated", evidence: signedEvaluatorPacket }`. Obtain a complete source manifest from the custody authority with `stream`, `generation`, `lane`, `first`, `last` and ordered `pages`. Each page is `[first, count, processingPageDigest(records)]`. The independent custody decision supplies the approved manifest and provider projections. A requester-supplied digest by itself supplies no custody authority.

```js
const processor = new RecognitionProcessor(localDatabasePath, {
  manifests: [approvedManifest],
  evaluationTrust,
  capacity: { issuer: capacityAuthorityId, publicKey: capacityPublicKey, observe: observeReservation },
});
const request = { stream, generation, first, records };
const binding = processor.permitBinding(request, { reservation, expiresAtMs });
const permit = signProcessingPermit(capacityAuthorityId, binding, capacityPrivateKey);
const outcome = processor.processBatch({ ...request, permit });
```

The permit-signing call belongs to the separate capacity controller. The processor only accepts its public key. An isolated synthetic E02 test can supply ephemeral capacity and evidence authorities and an active local fixture observation. A real caller needs an independently reserved resource, an authority that signs its permit and a current observation that confirms the reservation. Evidence approval and a quiet host cannot supply this signal. The review branch establishes neither hosted capacity nor a production issuer.

The permit binds the worker session, source scope, lane, exact page, reservation and a duration of at most 12 seconds. Each custody page is bounded to 256 records, with a 32 KiB canonical bound per normalized event. The worker checks capacity before source normalization, across rows and before commit. Revocation rolls back the uncommitted page and parks the asynchronous consumer. Fresh authority is required after restart. A source may resume from its durable checkpoint using a fresh permit. Unsupported work, unverifiable stable GitHub source identity, open eligibility and missing valuation stay pending. Repository publication and verification are preserved as scoped evidence. The processor derives work and purpose from trusted evidence and fixed rules and accepts no individual amount or band input.

## Replay and release boundary

The exact source-position, locator, revision and digest are preserved. A conflicting membership page leaves the frontier unchanged. A conflicting immutable artifact revision becomes a held observation without replacing the original. Source aliases share a global canonical work/purpose index across prospective and historical captures. An alternate work ID for the same artifact/purpose is held. When a different artifact claims another valued work for the same target and purpose, hold it until independent overlap clearance can distinguish the effects. Evidence can resolve an earlier pending observation, and new records preserve the previous decision.

Historical capture starts closed. An explicitly enabled local historical fixture can run only under its own signed permission and pause state after all approved prospective frontiers are complete. Historical capture is rate-free and its scope is restricted to synthetic fixture namespaces. The sealed pilot stays closed. No accounting release follows historical capture.

## Deferred source preparation and reads

`processDeferredPage(addressWithPermit, loadRecords, signal)` verifies the signed capacity permit and observes foreground permission before calling the loader. It allows one in-flight load per processor, relays cancellation or permit expiry, and observes current authority again before it hashes or writes a page. A contended SQLite sink yields without a synchronous lock wait. Reload the same source address with a fresh permit after a hold. The committed page and checkpoint still share one transaction.

Repository acquisition prepares C02/C07 and E01 evidence with immutable local Git objects and retained verification receipts. It supplies neither an award nor an accounting disposition.

- A mathematical transfer uses the original published statement, checks its ancestry and exact bytes in the downstream submission, and validates the accepted proof against the retained quotient/remainder profile. The profile covers A282504. One effect keeps both category labels. Priority, beneficiary and accounting gaps remain explicit.
- A measured proof replacement requires an exact first-parent single-file landing, the same statement in all three trees, an existing accepted receipt and the current legacy lexical counter. An ordinary accepted replacement alone leaves its supplemental category unresolved. An observed lexical reduction still requires independent supplemental impact and overlap evidence.

The worker's main path does not start Git or run Lean. Local acquisition can run the existing `tools/prooflen.py` metric. Only the exact prepared normalized event may match the independently supplied custody manifest. Evidence fitting a new scope or protocol remains pending until that protocol and its evidence source are validated.

Pass the exact `outcome.decisions[0].valuation` and `.resultDigest` to the separately governed accounting review interface when a supported case derives them. Missing accounting evidence can leave E02 held with a hypothetical amount. Beneficiary mapping follows the signed evaluator contract. Subsequent accounting must independently bind the computation, verify scope and cross-writer exclusivity, and reconcile before publication. This branch supplies no issuance authority.

The prior 66-pair resource-contention failure and deferred qualification hold remain in force. The 5% throughput and 10% p95/p99 thresholds and 12-second recovery limit are unchanged. The bounded transaction and pause behavior is local correctness evidence. Production qualification still requires authorized capacity and representative operating conditions.
