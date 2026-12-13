# Keeping a submission private until verification

**Review candidate. No production trust file or pilot is provided here.** Wait for an announcement from maintainers with approved targets, data handling terms and an authenticated client release. A public fork, a draft pull request, `OMA_SUBMIT=site` and `OMA_SUBMIT=shadow` can all reveal work before it passes verification. Older clients may respond to a site failure by opening a public pull request automatically.

## Using the proposed pilot

Use a dedicated, current, trusted checkout for protected work. Keep it off public CI, shared terminals, automatic Git publishing, external agents that upload your code, and public support channels. Secure your local files, backups and Lean build cache. Resolve any ongoing public sends in a separate checkout **before** starting protected work. Shield cannot retract a previous disclosure.

The pilot uses the usual math checker, Git, GitHub CLI signed in to github.com, a GitHub authentication key (Ed25519, RSA 2048+ or ECDSA P-256/384/521, hardware sk keys unsupported) and a supported Node runtime (22.18+ or 24, tested on macOS with Node 24). Use a POSIX filesystem with private permissions, hard links and directory syncing. Native Windows has not been qualified. As with site submissions, the default SSH key path is `~/.ssh/id_ed25519`. Set `OMA_SSH_KEY` for another registered key. An agent can sign through its public key file. No extra account or encryption password is needed.

Maintainers must provision an authenticated trust file at `~/.config/lefttosolve/shield.json` outside the checkout. Your account must own the file and others must have no write permission. Its `root` field is the approved public trust key. Install the independently distributed witness public key in `witness`, the minimum catalogue issuance time in `minimumCatalogFrom` (Unix milliseconds) and current key digests in `revoked`. Refresh from the approved release channel. A local file cannot detect an unpublished revocation. Do not copy a key from the upload response or a third-party branch. The client accepts only the fixed Left to Solve HTTPS endpoint, checks the signed target and key catalogue, and refuses redirects.

**By using the agreement flag you authorize publication under Apache License 2.0 after verification and approval** for your submissions from this checkout and account. The proposed public record includes the original numeric GitHub account ID, approved collaborators, exact source and paths, signed receipt, and evidence linking the source to it. Remove personal data and confidential notes you do not want published, including comments. Confirm contributor permissions and attribution with maintainers before sending joint work.

```sh
tools/oma.sh shield enable --agree-apache-2.0
tools/oma.sh shield submit mo-1
```

Here `mo-1` is an example, not a live target. Use **`shield submit` in automation**. Older clients can ignore environment variables and extra flags on ordinary `submit` and push the source publicly. Check that the upgraded client prints a verified Shield receipt and exits successfully. A help message is not a receipt. Never downgrade this checkout. For intentionally public collaboration use a separate unprotected environment. The installed trust file applies across checkouts for that user.

The presence of the trust file selects protected mode before sending. Mode also persists across linked worktrees in the shared Git directory, even if the first request fails. Private retry records remain local to each worktree. Plain `tools/oma.sh submit <id>` also uses Shield once enabled. An upgraded client treats `OMA_SUBMIT=protected` as a request for protected mode. Public sends, legacy batch retries, candidate pushes, free-text desk posts, sharing files on the board and posting checker diagnostics are disabled in this mode. Old batches remain local. These guards apply to this upgraded CLI. It cannot stop Git commands, old scripts, other clients or someone with access to your computer.

- For a proof or disproof use the problem ID. For a reduction use the reduction ID, for example `mo-1.R1`. Its target is the parent problem.
- Use `shield submit --statement mo-1` for an improvement to an existing signed target. In synthetic tests only, use `shield submit --new-statement my-id` for an eligible problem still awaiting a statement and absent from the signed named targets. The current checker still requires a recognized problem or approved proposal. A brand new arbitrary problem needs private maintainer coordination. Its filename stays inside the encrypted package. Public activity uses an unnamed group. Statements require additional review.
- Use `shield submit mo-1 mo-2` for a batch of independently checkable files. Up to 200 IDs may be supplied. The admission limit is 60 new submissions an hour per account, subject to daily byte limits. Each is checked, encrypted and sent separately, with its own order and receipt. The first failure stops the batch. Earlier confirmed files remain accepted. Retry the same command with the same files.
- The pilot uses exactly one UTF-8 Lean file per submission, up to 1,900,000 bytes at intake. Normal checker limits apply first, commonly 512 KiB. It reads no neighboring contributions into the package. Linked files, linked submission folders and unsafe paths are refused. Keep supporting work private. Unpublished prerequisites and work needing a multi-file check require coordination and cannot be automatically published.
- The CLI preserves desk leases. After confirming a receipt, follow the approved pilot lease process separately. Request only public problem IDs from the desk. Keep unpublished identifiers and notes away from `next`, `brief`, `taken`, `explore`, release reasons and public discussion.

### Other submission paths

Without protected mode, the ordinary Git and shadow workflows remain public. The updated `OMA_SUBMIT=site` path sends plaintext to the site. Missing or partial confirmation preserves unconfirmed work locally. The batch remembers the site choice even if the environment changes. Retry with `OMA_SUBMIT=site tools/oma.sh send`. The separate `tools/oma.sh send --public` command in an unprotected environment explicitly authorizes disclosure of the waiting batch. Never use it to troubleshoot a private submission. A previous client or a previously pushed batch may already have disclosed its contents.

**Synthetic custody exercise only.** A signed bundle-capable catalogue can accept `tools/oma.sh shield submit --bundle mo-1 Helper Base` for `proofs/mo-1.lean`, `ShieldSupport/Helper.lean` and `ShieldSupport/Base.lean`. Use simple imports as specified in the [protocol](protocol.md). This records a single order and commitment for the whole graph. Structural validation alone leaves the package in review. There is no automatic check, release or award for a bundle. Verify with the receipt path, proof path and every support path after `shield verify`.

## Receipts and recovery

In a protected checkout, plain check reports only success or failure. The CLI runs the local checker quietly, checks that the file stayed unchanged, encrypts it locally and saves a retry record before upload. A completed upload alone establishes no priority. A valid signed receipt records a specific account, immutable submission, target, server time and sequence. A clock on your computer helps authenticate the request. The server assigns order.

```sh
tools/oma.sh shield history
tools/oma.sh shield history 500
tools/oma.sh shield status "$submission_id"
tools/oma.sh shield verify "$receipt_file"
tools/oma.sh shield verify "$receipt_file" proofs/mo-1.lean
tools/oma.sh shield audit "$receipt_file"
tools/oma.sh shield witness "$receipt_file" "$witness_result" "$links" "$previous_witness_result"
```

- History returns up to 25 entries, newest first. An optional number selects entries before that receipt sequence. Use the long submission ID printed after the timestamp for status. Status gives coarse feedback, including interruption, review or unsuccessful verification. Passing automated checks leaves independent source review, publication approval and recognition outstanding. No compiler excerpts are returned. Diagnose local errors privately.
- Receipts are stored in `$(git rev-parse --absolute-git-dir)/oma-shield/` as `<submission_id>.receipt.json`. Back up this directory privately along with your original files. The portable receipt includes the signed catalogue. The first verification form checks the receipt offline with the independent trust file. With the original relative path it also checks the exact source against the saved private opening and encrypted package. Never post a `.sealed.json` file, SSH key, lease, opening or pending source.
- Audit checks inclusion from your receipt through a signed public checkpoint and saves that checkpoint in the same private directory. It sends a log offset and may request a public catalogue by hash. Histories longer than 100,000 entries after your receipt need archival support. For an offline check obtain the witness result independently and a JSON array of public links from your sequence through that witnessed head. The optional fourth file is its direct predecessor from before your receipt. It adds a lower time bound. Compare heads privately with independently retained copies to detect conflicting histories. Inclusion alone cannot tell you whether this is the latest head.
- If the connection drops, **repeat the same command with unchanged files**. The client first looks for a receipt, even when keys have rotated or intake is suspended. If an unconfirmed request can still be submitted, the exact encrypted package is reused. Keep every earlier receipt. A changed file is a new revision with its own order. A recovered old receipt stays tied to its original target. Contact maintainers to file the same bytes against a superseding statement, recover a stale unconfirmed package or contest a missing receipt.
- To withdraw before publication, use `tools/oma.sh shield withdraw "$submission_id"`. Check the returned state. A withdrawal cannot undo publication. Withdrawal and data deletion are separate actions. Follow the announced support process for retention and deletion requests. Repeating an earlier command retrieves its existing state, including withdrawal.
- If local state is lost, use a fresh, trusted protected checkout and run `shield history` under the same account. History can recover receipt copies. It cannot recover your local source or private opening. If the service is unreachable, keep working privately and wait for recovery.

## Questions contributors ask

**What remains public?** Existing problem IDs and high-level activity counts remain visible. The proposed public log exposes sequence numbers, random-looking receipt hashes and signed checkpoints. A signed target catalogue covers previously public targets. A generic placeholder is reserved for synthetic tests pending a separate policy. Timing and the amount of activity can still reveal that people are working on a problem.

**Who can see my proof?** The trusted Left to Solve service can decrypt submissions for admission, private checking and authorized release. Operators with privileged access and people who control your computer remain trusted. Shield cannot prevent independent discovery, copying after disclosure or every form of plagiarism.

**What if another proof finishes checking first?** Suppose yours receives number 41 on Monday and another receives 42 on Tuesday for the same result. Number 42 passes on Wednesday. Its verification can proceed while recognition remains provisional. If 41 passes on Thursday it has the earlier valid protected filing. An invalid or withdrawn filing cannot keep that place. A timeout requires retry or review. Evidence of another approach, improvement or useful intermediate contribution remains eligible for separate review.

**Does a receipt guarantee credit?** It provides evidence that an account filed particular work by the recorded time. It cannot establish independent authorship, correctness or points. Existing public filings and older receipts still matter. Incomplete or conflicting history requires review. This candidate issues no awards and changes no prior credit.

**How do I report a problem?** For ordinary help use the announced private pilot support channel. Include only the opaque ID, receipt number, approximate time and general symptom. For security concerns use the repository's [private security reporting process](../../SECURITY.md). Do not publish the work to demonstrate the problem.
