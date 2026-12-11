# Private shadow pilot and rollback proposal

A future approved pilot would run a separately scheduled reader on already available, authorized snapshots. Give it a distinct read-only source identity, a private output location, and its own resource budget. The existing submission, checker, acceptance, and result-writing workflows should run independently and finish without waiting for this reader. The shadow has no callback, required check, synchronous queue write, checker execution, or authority to write upstream.

1. Approve the exact reviewed snapshot manifest, scope, operator, temporary storage, retention period, and source grants. Verify one-way access and bounded polling. Budget snapshot transfer and retention independently of local ingest time.
2. Run one programme per invocation with `apply --programme Mathematics`, `apply --programme Physics`, or `apply --programme Biology`, retaining the same pinned manifest and isolated index. Keep malformed packets, missing artifacts, and writer faults visible as shadow exceptions. Keep affected claims unresolved. Require full-manifest reconciliation before relying on a private report.
3. Exercise an unavailable worker, corrupt packet, storage denial, both crash boundaries, and a switch to a rebuilt local index. On authorized infrastructure, check that operational workflows lack references to the shadow and compare their output and latency under representative load. Observe service identity, resource contention, and failures under the approved retention policy.
4. Any live integration, new infrastructure, disclosure, numerical use, or economic action requires separate authority. Preserve the existing operational holds and protected earned and owed obligations.

## Recovery

- **Interrupted event transaction.** Replay the exact approved packet into the shadow index. SQLite rolls back uncommitted events and artifacts.
- **Interrupted checkpoint.** Replay the approved packet. Committed event keys are idempotent and the replay records the missing checkpoint.
- **One programme unavailable.** Run the healthy programme selectors independently. Restore the affected programme from an approved snapshot and reconcile the full manifest before reading the combined report.
- **Suspected corruption.** Retain the failed copy privately. Rebuild a fresh isolated database from the sealed approved inputs, require a clean full reconciliation, then switch the private reader's local database reference.
- **End of pilot.** Stop or disable the independent job. Revoke its read-only identity when appropriate. Retain the last reconciled SQLite file, manifest, and fault records per the approved private retention policy. The candidate has no operational hook to revert. Keep authoritative stores and original evidence custody in their existing workflows.
