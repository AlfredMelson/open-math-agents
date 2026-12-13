# Independent checkpoints and disaster recovery

Review candidate only. Use synthetic data, owner-only directories on encrypted local filesystems and isolated hosts. No service is provisioned. The [operator](../../tools/shield/operator.mjs), [offline custodian](../../tools/shield/custody.mjs) and [contributor](contributor.md) have different responsibilities. A second process using the same machine and administrator exercises the protocol but cannot establish operational independence.

## First use

1. Set private file creation permissions with `umask 077`. Use absolute, canonical paths, 0700 directories and 0600 regular files without links. Establish the roles and trusted base described in [operations](operations.md). Keep root, witness, comparison and release private keys off the broker. Keep each recovery private key with a different custodian. Install the distinct Ed25519 witness public key in broker and client trust files. Set `custodians.data` and `custodians.escrow` to different canonical RSA-3072 public PEM keys. Neither may be an envelope key.
2. With both service flags false and the gateway closed, initialize a **new** database once. Only on first use omit the stamp and use a zero receipt floor. Fetch the independently stored latest journal tip before resuming any previous deployment. A restored instance cannot bootstrap itself.
3. On the witness host prepare a private JSON file with `root`, `witness`, `privateKey`, empty private journal `directory`, `last` (64 zeroes at genesis) and approved `policy` digest. Independently validate the catalogue, ordered image lists, release and review roles including historical archives, index key commitment and revocation set against the signed change record. Compute the approved digest using `policyId` in [witness.mjs](../../tools/shield/witness.mjs) on the trusted configuration review host. Transfer only the digest through the approval channel. Do not copy the broker configuration to a witness or accept a digest just because a packet supplies it.
4. Use new file names on each operation. Transfer the signed proposal and return record over separately authenticated private channels.

```sh
node tools/shield/operator.mjs propose "$config" "$proposal"
# On the independent witness host
node tools/shield/custody.mjs witness "$authority" "$proposal" "$result"
```

The witness verifies the signed catalogue, checkpoint, consecutive links from its previous head, unchanged or increasing epochs, observed clock, predecessor hash and approved policy. It publishes only a complete synced successor to its journal, using a link that cannot replace an existing successor. Record the returned `last` digest separately from the journal, advance the authority configuration monotonically and retain prior heads on a second independent system. If interrupted after journal commit, reconcile the numbered stamp and recompute `hash('witness-id',stamp)` before issuing any successor. Never delete a journal entry to make the command succeed.

5. Authenticate the returned `stamp` and `last`, advance the broker configuration atomically with both and set `floor` to `stamp.floor`. Separate custodians should retain the signed tip. Reopen the broker only after comparing the latest independent head. The listener uses an immutable snapshot. Issue a new checkpoint at least every minute and rotate listener instances with fresh configurations, draining old connections and removing old socket routes. The reference broker stops new admission after five minutes without a fresh witness. Use separate socket paths during handover. Never recycle an old configuration after a policy change. For a long-running worker, keep the same private configuration path and atomically replace its contents with each approved stamp. Before recording success the operator rereads it, checks the worker and policy still match, validates the refreshed witness and checks the deadline again under the write lock. Checkpoint before a gap of 100,000 receipts. Verify refresh cost, restart behavior and clock skew on the intended host before choosing a production supervisor.
6. Run `health` and `audit` in isolation. Closed intake intentionally reports unready. Missing or stale witness, missing object, approval mismatch or audit error blocks opening. Retain the counters privately. Alert separately on overdue and lapsed work. Older terminal records lacking independent validation fail the strict audit. Preserve their original receipt and publication history, block cutover and obtain independent evidence reconciliation. Do not write a synthetic validation digest to grandfather them.

## What a witness can establish

The signature covers the independently observed time, prior stamp hash, serial, root and witness IDs, catalogue epoch and ID, policy and the receipt and operation floors. Receipts stay private. The broker checks receipt times against the last witnessed boundary. The witness verifies the public chain extension and rejects stale or inconsistent checkpoint clocks. Contributors can independently compare a receipt and its links with an authenticated stamp and its direct predecessor. Compare retained heads between observers. Escalate a fork, missing promised inclusion, conflicting same-epoch catalogue, disputed clock or rejected predecessor immediately.

The witness receives digest and count commitments to private operation tables. It can detect count regression or same-size digest changes but cannot independently reconstruct growing private tables. Restore checks their exact prefixes. A dishonest signer can withhold an unwitnessed tail or misstate time inside the observation interval. A witness that loses its own independently pinned tip is vulnerable to rollback. Require independent retention of every acknowledged operation and reconcile all contributor-held acknowledgments. No witness establishes authorship, mathematical validity, completeness of external routes or award eligibility.

## Routine rotation and compromise

Stop writes, drain workers, disable admission and release, get an exact fresh stamp and archive first. On the review host prepare a newer signed catalogue with matching private keys, retaining every wrapping key needed by live objects and the original review and release authorities and ordered image lists needed by prior releases. Keep the same database, root and index. No deletion from the revocation set.

```sh
node tools/shield/operator.mjs rotation "$config" "$next" "$record"
```

This checks the transition without installing it. Reconcile the digest, independently approve the next policy and minimum client epoch, replace the broker configuration atomically with the old stamp still pinned, then propose and witness the new epoch. Until then live operations fail the policy check. Exercise old history, private opens and a fresh synthetic submission. If interrupted, inspect the latest witness first. Once the new epoch is witnessed do not revert the old policy. Use a newly approved forward transition or remain suspended. Suspected compromise is a separate incident. Stop intake, claims and publication, preserve the affected interval, revoke compromised material, replace trust through authenticated distribution and obtain independent review of affected history. Do not use routine rotation to override a disputed authority.

## Backup and recovery drill

Quiesce writes including status nonces and withdrawals during the final snapshot. Ensure the private staging filesystem has capacity for a full local copy. Keep media access and audit records separate.

```sh
node tools/shield/operator.mjs archive "$config" "$new_archive"
# In a separate, disconnected recovery environment under joint control
node tools/shield/custody.mjs restore "$recovery" "$new_archive" "$new_private_directory"
```

The archive is a [SQLite online backup](https://www.sqlite.org/backup.html) checked against the exact authenticated history. A signed manifest binds the stamp, approved policy, custodian keys and two separately encrypted streams. Both use a fresh AES-256-GCM key and IV with RSA-OAEP SHA-256 wrapping and authenticated context, label, wrapped key and IV. One stream contains the database, the other only index and unwrap keys. No signing key is backed up here. After interruption isolate any abandoned private staging directory before restarting. Never export scratch copies. A completed archive contains only `manifest.json`, `data` and `escrow`.

The private recovery JSON contains authenticated `stamp`, independently retained `last`, witness public key `witness`, the matching public broker `policy` (exclude secrets) and `keys.data` and `keys.escrow` under joint control. The local exercise brings these keys together temporarily. Production requires an approved key service or equivalently protected recovery host. The restore authenticates both streams, checks the exact history, verifies private openings, release evidence and database integrity, then atomically installs a new owner-only directory with `store.db` and `sealed-state.json`. Both activation flags remain false. Never restore over existing state. Destroy temporary recovery secrets per approved policy.

Compare every later acknowledgment, release, purge and withdrawal before permitting any restart. A backup older than the independently pinned tip is refused. Reconstruct the exact missing tail from an authenticated operational replica before attempting another recovery. The supplied snapshot tooling does not replicate a live WAL. Missing continuity, a missing key, incompatible approval evidence, an untested old binary or a disputed witness means remain closed and preserve reservations. Follow [rollback and incident handling](operations.md#rollback-recovery-and-support). No recovery action sends source to a legacy service or public Git.
