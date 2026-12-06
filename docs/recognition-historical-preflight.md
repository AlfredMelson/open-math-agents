# Historical recognition intake preflight

**Closed for intake and review.** This local preflight checks approval paperwork against the existing rate-free pilot. It reads no case evidence and has no path to enable intake, scoring or settlement. The processor's separate synthetic historical fixture gate is unchanged.

## Retained scope

| Source | Bounded evidence | Missing effective cutoff or coverage |
| --- | --- | --- |
| Ordinary PR publications | 20 publications in two adjacent first-parent ranges of ten each. A1 runs from `8cb556b86983aaab47563911cae59543d16fe637` (exclusive) through `8a78cf725987456a7025f7342324e35d12a15cee` (inclusive). A2 ends at `f3ed8d0cc7dcced957fa2731d9fd095f18376b14` (inclusive). | Other repository history, routes and wall-clock completeness. |
| Selected public dossiers | Ten selected observations in nine dossiers. The older 409 report inventory has observed date labels from December 1 through 3, 2026 and is outside this pilot. | General issue and review coverage, original edited/deleted revisions, and an effective intake cutoff. |
| Batch and site receipts | Separate source generation, exact batch members, receipt hashes and checkpoint required before completeness can be established. | Owner custody and completeness, suppressed or late members, and receipt-to-publication binding. |
| Nested reductions | Separate root, hypothesis, accepted child and closure evidence required. | Full lineage and eligible prior recognition across paths, and an effective cutoff. |
| Team notes, Wiki and operations | Outside this pilot. | No acquisition or expansion authorized. |
| Legacy accounting | Earlier investigation used `2026-12-04T00:00:00Z` as its exclusive comparison cutoff. Zero contributor balances had a comparable same-cut view. | Same-cut SQL balances, KV epoch and cursors, and D1 outcome marker. The investigation date supplies no effective ledger cutoff. |

Scope caps are six first reviews, 240 combined staff minutes and ten manual escalations. Stop at the first unverified gap in any source. Record one complete watermark per source scope and report observed versus effective time, inspected denominator, captured, duplicate, held and missing-evidence counts. A temporal cutoff for one source never authorizes or measures another.

## Authorization review

`planHistoricalSources(scopeBytes)` accepts the pinned execution manifest as bytes. `preflightHistoricalIntake({scopeBytes, authorizationBytes, receipts, trust, nowMs})` checks the existing v1 authorization shape, the exact scope and readiness digests, the frozen historical ruleset binding and the isolated rate-free purpose. Custody covers ten source pins and two supporting context pins. Each must bind the exact digest, retained-public provenance, restricted access and permitted use. Named operator, custodian, review authority, maintainer and reviewers need active grants throughout the run. The review authority must approve both appointments and case-specific independence references for every assigned dossier. One actor or signing key cannot fill separate roles, and each primary and secondary pair must be distinct.

Load `trust` out of band as a `Map` keyed by authenticated actor ID with `role`, `publicKey` (Ed25519 `KeyObject`), `activeFrom` and `activeUntil` (UTC seconds). Role grants for trusted maintainers, custodians and reviewer authorities authorize receipt verification. Grants for the named operator and reviewers bind their identities and appointments. For an otherwise approved v1 authorization, each of the three authorities signs the UTF-8 bytes returned by `historicalAuthorizationMessage(role, actorId, authorizationDigest)`, with `authorizationDigest` equal to SHA-256 of the exact approved authorization bytes. Pass `{ actorId, signature }` receipts under `maintainer`, `custodian` and `reviewAuthority`, with signatures encoded as base64url. Supply only current, unrevoked grants from the owner-approved trust source. The preflight validates signatures and references. The appropriate authorities must still authenticate the people, establish case-specific independence, verify actual retention and access controls, and clear the separate resource and intake gates.

The retained authorization form is unsigned and grants are absent. Nothing was activated. The passing signed test uses synthetic authorities and still returns `intakeEnabled: false`. The test fixtures are byte-identical copies of the retained scope manifest and unsigned template. They contain pointer metadata and counts only.

```sh
sandbox-exec -p '(version 1) (allow default) (deny network*)' \
  node --test tests/recognition-historical-preflight.test.mjs
```
