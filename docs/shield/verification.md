# Private Lean verification

**Review candidate. G12, G13, G14, G16 and G24 remain blocked for deployment.** The broker's `verified` state records the configured checker's decision. Publishing needs separate approval. Keep the release and accounting integrations off pending independent qualification on private Linux infrastructure.

## Existing behavior and trust boundary

At [acf4bca](https://github.com/lefttosolve2/open-math-agents/tree/acf4bcaab6c2f8bef93ec6304e5b838ca88d34b2), the current [PR job](../../.github/workflows/check-proof.yml) stages a single Git blob, tests replacements using [prooflen.py](../../tools/prooflen.py), lints and invokes [check.sh](../../tools/check.sh). Its artifact includes the verdict and may contain diagnostics. [Batch checks](../../tools/batch_check.sh) use a private build tree with Bubblewrap and may delegate to a checking service. [Site lanes](../../tools/site_batch.sh) have additional filing and publication checks. Credentials, queues, remote dispatch, caches and public logs from these pathways are unsuitable for confidential work without new operational qualification. Shield invokes none of those jobs.

The [catalogue](https://github.com/lefttosolve2/open-math-agents/blob/acf4bcaab6c2f8bef93ec6304e5b838ca88d34b2/data/catalog.json) blob is `10e6e697b302cac7a54d10e514cf5295230a034a`. Its formal-conjectures pin is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. [The pinned toolchain](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lean-toolchain) is 4.33.1. [Lake's manifest](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lake-manifest.json) binds Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Reproduce the baseline pins and policy hashes with a full trusted clone.

```sh
base=acf4bcaab6c2f8bef93ec6304e5b838ca88d34b2
git rev-parse "$base:data/catalog.json"
git show "$base:data/catalog.json" | python3 -c 'import json,sys; print(json.load(sys.stdin)["meta"]["upstreamCommit"])'
git ls-tree "$base" -- tools/check.sh tools/lint.py tools/oma_guard.lean tools/oma_stage.lean tools/oma_audit.lean tools/prooflen.py
```

[Lean's elaboration](https://lean-lang.org/doc/reference/latest/Elaboration-and-Compilation/) can run code. [Lean's validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) recommends independent comparison for adversarial input. Treat every module, build script and writable file in a compilation as untrusted. Lint is an acceptance rule. The process boundary carries the isolation requirement.

## Pinning and provisioning

An operator derives the private worker allowlist from reviewed Git objects. Use an independently verified, complete SHA for a release with a clean dependency history. Pass only already-public target paths. The following example illustrates generation for a catalogue problem using the earlier pin.

```sh
python3 -I tools/shield/worker.py targets "$base" proofs/Erdos3.erdos_3.variants.gowers.lean > "$private/targets.json"
```

The Python command and image use the same `pins` function. The worker policy contains the approved `image` digest reference and the resulting `targets` array. The signed client catalogue contains each distinct four-field target once with `path` removed. Require one target per problem and one private record per (base, path). Include every authorized path in that private allowlist. Do not construct either list from a submission. Unknown bindings require review.

* `statement` hashes compact UTF-8 JSON of the array ["LTS/Shield/statement/v1", upstreamCommit, source]. For a catalogue target the source tuple is ["catalogue", module, declaration]. For a merged extra statement or step it contains the kind, public statement or reduction ID and SHA-256 of that exact source. A step's hypothesis is distinguished in the proposition.
* `proposition` hashes ["LTS/Shield/proposition/v1", problem, module, target] in the same encoding. The target is the exact goal resolved by lint, including its import and absolute declaration or hypothesis name. These are lookup identities. They cannot establish semantic equivalence between reformulations. Preserve proof, disproof, reduction and improvement evidence separately when deciding credit.
* `base` pins the checker, catalogue, dependency closure and historical paths. A changed dependency or ambiguous target warrants a hold even if a digest of a single source is unchanged. Before recording an approval, compare the pinned target and shortest-proof eligibility again with the current publication base. Hold superseded versions for review.

Build offline on an authorized private machine. The runbook assumes a clean, audited base image by digest in `runner` with /opt/lean/bin, a complete /opt/fc at the catalogue pin including sanitized Git metadata and warm .lake dependencies, Python 3.11+, Bash, Git and GNU coreutils. Build those caches from trusted inputs at the exact pin using [warm-lean-cache.yml](../../.github/workflows/warm-lean-cache.yml) as the dependency checklist. No credentials, writable shared caches, Docker volumes, deployment environment defaults, secrets in layers or user worktrees. Verify pinned dependencies, layer provenance, signature and daemon policy before allowing the digest. A credential-free, maintained image must be supplied by operations.

```sh
set -euo pipefail
context=$(mktemp -d)
mkdir "$context/oma"
git archive "$base" tools data content/proposals proofs reductions statements | tar -xf - -C "$context/oma"
printf '%s\n' "$base" > "$context/oma/BASE"
cp tools/shield/worker.py tools/shield/worker.Dockerfile "$context/"
docker build --network=none --pull=false --build-arg "RUNNER=$runner" -f "$context/worker.Dockerfile" "$context"
```

Verify the archive against the intended tree, including file modes, the selected checker and supporting data. Reject unexpected symlinks, Git filters, namespace collisions, partial archives and any FC dependency mismatch. Record the reviewed image's immutable registry digest independently and provision that exact image locally. The runtime cannot pull. Never build from a contributor's archive. No image was built or pushed during local qualification.

## Execution

1. The private broker claims an expiring attempt. [Store.read](../../tools/shield/store.mjs) verifies signature and object binding, authenticated decryption and the exact opening before dispatch. The broker owns keys and durable state. The checker receives only one job's UTF-8 file and target pins through stdin. No identity, opening, receipt, provider credentials or host mount goes into the job. Keep the Docker socket exclusively on a dedicated, trusted host. A compromised broker or daemon remains privileged.
2. [The launcher](../../tools/shield/worker.mjs) requires Linux, an explicit allowlist and an immutable locally provisioned image. No remote Lean service, public CI, plaintext Git or in-process execution fallback. The disposable container has no external network, a read-only image, private namespaces, UID 65534, no capabilities, no privilege escalation, no core files or Docker logs and a 3 GiB tmpfs. Limits are two CPUs, 8 GiB including tmpfs, no swap, 128 processes, and 3,400 seconds with a 15-second kill grace. The parent has a separate deadline below the lease. See [Docker run](https://docs.docker.com/reference/cli/docker/container/run/), [memory and CPU](https://docs.docker.com/engine/containers/resource_constraints/), [tmpfs persistence risks](https://docs.docker.com/engine/storage/tmpfs/) and [seccomp](https://docs.docker.com/engine/security/seccomp/). Disable host swap, tracing, core dumps, automatic diagnostics and crash uploads for the trusted broker as well.
3. [The image entry point](../../tools/shield/worker.py) checks effective [cgroup v2](https://docs.kernel.org/admin-guide/cgroup-v2.html) limits, network interfaces, privilege flags, seccomp mode and mounts. Missing evidence yields retry. It recomputes pins, checks ambiguous imports, uses a disposable FC project with immutable packages and invokes the original checker. Replacement proofs must pass the existing 5% and 20-character shortest rule. The checker lints, stages modules, verifies the FC commit, builds the target, invokes Lean, rechecks the exact statement with [oma_guard.lean](../../tools/oma_guard.lean), then audits axioms. The allowed axioms remain propext, Classical.choice and Quot.sound. Candidate bytes must still agree after the check.
4. Only the trusted wrapper's explicit process status is consumed. It checks checker exit, expected verdict fields, binding, theorem, polarity and acceptance reason. Other exits, container failures and timeouts are retried or held. Compiler text and verdict files stay in the guest. The release reviewer must separately check policy, attribution and publication eligibility. A receipt, successful lint, arbitrary output, empty exit or a review decision cannot alone authorize publication.

Statements need fidelity review. Value questions need independent answer review. Unknown targets, multiple files in one envelope, unqualified paths and unapproved replacements remain held. Submit independently checkable files as distinct envelopes. Retries preserve the receipt. A signed decision names the current review event and can requeue or disqualify that attempt. An ambiguous compilation failure, a lint refusal or an unsupported goal needs review. A failed check does not imply malicious behavior. Before release, a separate signed comparison must bind the receipt, the attempt and a digest of the evidence. A different authority signs the proposed release including that comparison. Changing a held statement into a verified proof requires a separate qualified workflow.

## Qualification boundary

Run `node --test tests/shield-worker.test.mjs`, `python3 -I tests/shield-worker.py`, then `python3 -I tests/shield-worker.py --lean` with the actual Lean 4.33.1 toolchain bin directory at the front of PATH, plus Bash, Git and GNU timeout. Only fixed synthetic sources run on the host. The last command builds a tiny temporary formal-conjectures fixture importing Lean. It does not retrieve a contributor's proof or require Mathlib.

Local macOS arm64, Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Python 3.14.3 and Node 24.21.0 passed both launcher tests and all five Python tests including the real Lean fixture. A correct proof and reduction passed. A type mismatch and sorry failed. Changed statement, proposition, base and duplicate proof were held. The launcher test uses a stub process, including for errors, signals, key omission and non-verdict outputs. The controls test uses a synthetic procfs and cgroup tree. During development the host denied redirecting a verdict via /dev/stdout. The wrapper now uses an explicit private verdict file and reads the original open descriptor. No Linux daemon or approved production image was available.

Before pilot, independently run the image with synthetic jobs for fresh and warm caches, merged dependencies, disproofs, step targets, replacements, all policy exceptions, termination, timeout, memory pressure and repeated jobs. Attest effective namespaces and deny unrelated files, credentials, egress, shared cache writes and cross-job persistence. Inspect daemon, host supervisor, swap, telemetry, temporary data and recovery after forced termination. Record only aggregate results. Compare decisions, CPU, peak RSS, storage and throughput with the same pinned checker, limits and caches. A failed runtime invariant or unaccounted verdict must suspend intake and publication while preserving accepted ciphertext.

The checker and Lean currently share a guest UID. A compromised guest can invalidate its own result. Host flags, exit codes and lint cannot establish adversarial mathematical trust. Require an independently isolated comparison of the exact accepted declaration and dependencies against the reviewed statement before enabling release, plus external image and host qualification. Timing, resource side channels, privileged access and deployment-specific telemetry remain residual risks. Keep all release flags disabled until these controls are qualified.
