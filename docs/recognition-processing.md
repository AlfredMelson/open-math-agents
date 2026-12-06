# Contribution processing and historical recognition

The off-path processor consumes custody-approved source pages and uses the existing repository adapter and evaluators. It commits observation receipts, content-addressed facts and the source checkpoint together. Exact replay returns the original capture receipts. A separate read of a complete configured cut determines the current local hypothetical disposition. Award accounting and publication use their separate interfaces.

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

The permit binds the worker session, source scope, lane, exact page, reservation and a duration of at most 12 seconds. Each custody page is bounded to 256 records with a 32 KiB canonical bound per normalized event. The worker checks capacity before local normalization, across rows and before commit. Revocation rolls back the uncommitted page and parks the asynchronous consumer. A source may resume from its durable checkpoint using a fresh permit. Unsupported work and unresolved source identity remain pending. Repository publication and verification are preserved as scoped evidence.

## Replay and release boundary

The exact source-position, locator, revision and digest are preserved. A conflicting membership page leaves its frontier unchanged. Multiple contents at an immutable coordinate remain available for review as a conflict. Capture does not select a winner for a target, work, effect or purpose.

`reviewTarget({ targetId, purposeId, permit, effects })` uses a separate capacity permit from `reviewBinding` and `signReviewPermit`. It reads one consistent SQLite snapshot with every configured manifest complete. Current assessments use only the relevant policy and source, identity and accounting signing dependencies. The fixtures can supply a `signEffectMapping` receipt from an independently configured authority. Its exact cut and scope bind work aliases, canonical effect IDs, evaluator result digests and accounting scope. Missing or inconsistent mapping, compared evidence or accounting remains held. A local hypothetical outcome carries no writer clearance. The configured cut is not proof of global source continuity or production authority.

The receipt format uses a fresh SQLite store. Preserve stores from earlier prototypes and replay the retained approved manifests into a new one. There is no in-place upgrade of prior receipts.

Historical capture starts closed. An explicitly enabled local historical fixture can run only under its own signed permission and pause state after all approved prospective frontiers are complete. Historical capture is rate-free and its scope is restricted to synthetic fixture namespaces. The sealed pilot stays closed. No accounting release follows historical capture.

## Deferred source preparation and reads

`processDeferredPage(addressWithPermit, loadRecords, signal)` verifies the signed capacity permit and observes foreground permission before calling the loader. It allows one in-flight load per processor, relays cancellation or permit expiry, and observes current authority again before it hashes or writes a page. A contended SQLite sink yields without a synchronous lock wait. Reload the same source address with a fresh permit after a hold. The committed page and checkpoint still share one transaction.

The same isolated process can reuse an opaque `prepareProcessingPage(records)` result after custody preparation. The worker still compares its digest and row count with the independently approved manifest. Cloned, deserialized and caller-manufactured handles are rejected. Budget custody preparation and every retained handle separately from worker activity inside a permit.

Repository acquisition prepares C02/C07 and E01 evidence with immutable local Git objects and retained verification receipts. It supplies neither an award nor an accounting disposition.

- A mathematical transfer uses the original published statement, checks its ancestry and exact bytes in the downstream submission, and validates the accepted proof against the retained quotient/remainder profile. The profile covers A282504. One effect keeps both category labels. Priority, beneficiary and accounting gaps remain explicit.
- A measured proof replacement requires an exact first-parent single-file landing, the same statement in all three trees, an existing accepted receipt and the current legacy lexical counter. An ordinary accepted replacement alone leaves its supplemental category unresolved. An observed lexical reduction still requires independent supplemental impact and overlap evidence.

The worker's main path does not start Git or run Lean. Local acquisition can run the existing `tools/prooflen.py` metric. Only the exact prepared normalized event may match the independently supplied custody manifest. Evidence fitting a new scope or protocol remains pending until that protocol and its evidence source are validated.

The disposable integration harness separately exercises the shadow writer on the reviewed synthetic value. Operational accounting still requires its own effective authority, immutable decisions, an independent cross-writer fence and reconciliation before publication. [Receipt-native results and qualification decision](contribution-points/receipt-native.md)

The prior 66-pair resource-contention failure and deferred qualification hold remain in force. The 5% throughput and 10% p95/p99 thresholds and 12-second recovery limit are unchanged. The bounded transaction and pause behavior is local correctness evidence. Production qualification still requires authorized capacity and representative operating conditions.
