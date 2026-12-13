# Private Lean verification

**Review candidate. G12, G13, G14, G16 and G24 remain blocked for deployment.** In operator mode `verified` means a certificate passed a separate kernel replay for the pinned goal. Source fidelity requires a signed independent comparison before release. Keep the release and accounting integrations off pending independent qualification on private Linux infrastructure.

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
[[ "$runner" =~ @sha256:[0-9a-f]{64}$ ]]
context=$(mktemp -d)
mkdir "$context/oma"
git archive "$base" tools data content/proposals proofs reductions statements | tar -xf - -C "$context/oma"
printf '%s\n' "$base" > "$context/oma/BASE"
cp tools/shield/worker.py tools/shield/worker-*.lean tools/shield/worker.Dockerfile "$context/"
docker build --network=none --pull=false --build-arg "RUNNER=$runner" -f "$context/worker.Dockerfile" "$context"
```

Verify the archive against the intended tree, including file modes, the selected checker and supporting data. Reject unexpected symlinks, Git filters, namespace collisions, partial archives and any FC dependency mismatch. Record the reviewed image's immutable registry digest independently and provision that exact image locally. The runtime cannot pull. Never build from a contributor's archive. The qualification image contains synthetic targets only. Never authorize that digest for real work. A production runner needs immutable prebuilt target modules and reviewed package search paths. Require exact staged source matches including the complete dependency closure, a correct cache provenance record and mode 0644 or 0755 for all required root-owned files.

## Runtime and trust boundary

The broker opens the receipt-bound ciphertext, checks the exact target and path against the allowlist, and sends a single file with its public pins through stdin. Separate Docker runs use the same locally provisioned digest with different UIDs and no shared scratch. Each runs with a read-only root, a 3 GiB noexec tmpfs, no external network, no host mounts, no capabilities, no privilege escalation, the default seccomp filter, disabled logging and core dumps, private namespaces, two CPUs, 128 processes, and an 8 GiB memory ceiling inclusive of scratch. The [launcher](../../tools/shield/worker.mjs) sets internal deadlines of 3,000 and 450 seconds with a 15-second kill grace. Outer deadlines total 3,530 seconds within a one-hour lease. Use one job per lease window for long checks.

[The entry point](../../tools/shield/worker.py) checks effective cgroup v2 settings, privilege flags, networking and mount options. Docker may leave memory.swap.max at max when no swap is configured. In that case the worker requires zero kernel SwapTotal, an empty device list and zero swapped cgroup bytes together. Missing evidence is a fault. Keep the host permanently swapless. Review [Docker run](https://docs.docker.com/reference/cli/docker/container/run/), [memory and CPU](https://docs.docker.com/engine/containers/resource_constraints/), [tmpfs persistence risks](https://docs.docker.com/engine/storage/tmpfs/), [seccomp](https://docs.docker.com/engine/security/seccomp/) and [cgroup v2](https://docs.kernel.org/admin-guide/cgroup-v2.html).

1. **Untrusted compilation.** UID 65534 runs the unchanged checker and Lean together. It recomputes pins, checks ambiguous imports, applies the shortest rule, lints, builds a private copy of the pinned project, stages prerequisites, checks the exact proposition with the existing statement guard and audits axioms. A candidate passing those checks is elaborated again in that same disposable container. The [exporter](../../tools/shield/worker-export.lean) emits a dependency-ordered JSON representation of local declarations. This UID could change a verdict or invent the entire output. No producer exit, text or byte sequence independently establishes success or disqualification.
2. **Independent replay.** Once compilation ends the broker forwards at most 8 MiB of opaque data to a new container. UID 65533 receives the original input from the broker, recomputes its pins, repeats lint and the replacement rule, checks the FC revision, and requires prebuilt immutable imports. A merged target's source must match the pinned public blob. The validator never runs submitted Lean or imports producer modules. It generates a fixed Lean program using only validated identifiers, the pinned [statement guard](../../tools/oma_guard.lean) and [decoder](../../tools/shield/worker-replay.lean). The decoder accepts at most 4,096 theorems and safe definitions. It builds expressions as data, synchronously checks each declaration in the kernel, forbids direct use of the catalogue theorem, and checks transitive axioms against propext, Classical.choice and Quot.sound. The guard checks the expected theorem and exact goal, polarity, universe parameters and, for reductions, the ordered local Prop definitions. No submitted tactics, initializers, custom syntax, cache files, paths or plugins enter the replay.
3. **Evidence and release.** After replay succeeds, the broker requires the exact digest response to a fresh challenge and the certificate hash. The challenge detects stale or mismatched output. Trust rests on the fresh isolated validator and the approved image. The broker binds the image, original target, ordered files and certificate digest with the protocol's validation domain. Operator mode requires that digest in the verification evidence, tied to the receipt leaf and attempt. A separate reviewer signs the independent comparison evidence and a different release authority signs publication. Their signatures bind that exact verification. No compiler diagnostics, declaration data or source appears in the public evidence or Docker logs.

A malicious producer could submit a different valid proof of the same proposition, or prove an implication from different hypotheses. Kernel replay establishes the mathematical claim represented by the certificate. It cannot establish that the submitted source produced exactly those declarations, that the hypotheses faithfully express the proposed reduction, or that a translation captures its informal statement. Before signing, independently compare the exact receipt opening, declaration and full dependency closure, including all hypotheses, against the intended statement and approved toolchain. Retain the comparison evidence privately and bind its digest in the review signature. The store verifies that signature and binding. A human or independently qualified comparison service must actually perform this review. A receipt, replay result or successful lint alone cannot authorize recognition.

## Scope of checker parity

The baseline is the repository's [checker](../../tools/check.sh), [lint](../../tools/lint.py), [guard](../../tools/oma_guard.lean), [value audit](../../tools/oma_audit.lean), [staging](../../tools/oma_stage.lean) and [proof length](../../tools/prooflen.py). The reviewed [#272717 head](https://github.com/lefttosolve2/open-math-agents/pull/272717) at `0a0e4928a809188b1f8db0acbdad3e021a9a4d20` updates the site's length scanner and tests. The worker keeps using prooflen.py for eligibility. Recheck the current publication base, current shortest proof and dependency closure before any approval.

| Synthetic case | Existing decision | Protected outcome |
| --- | --- | --- |
| Catalogue proof, disproof, merged statement proof, merged reduction step | Kernel and axiom checks pass | Replay permitted with exact target pins and immutable warmed imports |
| New reduction | Guard checks ordered implication with two to four hypotheses | Replay checks local definitions and implication. Held for exact hypothesis comparison even if kernel replay passes |
| Replacement | At least 5% and 20 characters shorter by prooflen.py | Both containers require that rule. All replacements held until the shorter source itself is independently certified |
| New translation | One sorry in main can elaborate pending review. Vacuous statement rejected | Held for fidelity review. No automatic translation verdict |
| Placeholder value and specialist-only formula | Value may pass the special audit. Formula-by-person exception refuses an automatic proof | Both held for review |
| Incorrect term, sorry in proof or altered certificate | Reject or fail to compile | No success. Untrusted rejection never permanently disqualifies |
| Changed base, goal, source identity or ambiguous module | Different binding or missing prerequisite | Hold mismatched pins. Inconsistent trusted image or missing cache retries |
| Unsupported expression, large certificate, step disproof, bundle or unapproved path | Some cases need additional policy or tooling | Hold for review |

The qualified fixture exercises two reduction hypotheses. Three and four, nontrivial universes, additional Mathlib imports, names requiring escapes, legacy modules, long certificates and the full catalogue remain unqualified. The decoder deliberately has a restricted representation and replay imports only the trusted target closure. Some valid files will require review. Existing 512 KiB lint limits and named exceptions still apply below the envelope's independent byte cap. A timeout, kill, unreadable image, missing data or failed launch is retryable. An ambiguous compilation failure or replay mismatch goes to review. Exhausted retries preserve the receipt.

## Reproduction and limits

Run only fixed synthetic inputs in an authorized environment. Put the Lean 4.33.1 toolchain bin directory at the front of PATH with Python, Bash, Git and GNU timeout available.

```sh
node --test tests/shield-worker.test.mjs
python3 -IB tests/shield-worker.py --lean -v
```

The Python suite uses a tiny local git project and an import-only Mathlib stub. It compares real checker decisions and independent replays without real submissions. The launcher suite uses simulated child processes for wrong challenges, oversized proof data, crashes and retries. For isolated Linux qualification, use [the synthetic builder inputs](../../tests/shield-worker.py) to provision the fixture below in an empty private staging directory. Start with a credential-free Linux runner containing the required binaries. Include only the reviewed tools listed above, large_proofs.txt and any applicable step policy marker in context/oma/tools. Use a disposable guest or equivalent dedicated test environment. Build the fixture as part of the test runner before creating the worker image.

```sh
python3 -IB -c 'from pathlib import Path; import runpy; runpy.run_path("tests/shield-worker.py")["synthetic"](Path("/opt/fc"), Path("context/oma"))'
(
  cd /opt/fc
  git init --template= -q
  git add .
  git -c user.email=fixture@example.invalid -c user.name=Fixture commit -qm fixture
  lake build FormalConjectures.Synthetic Mathlib OMAStatements.S_extra OMAReductions.R_synthetic_R2
)
python3 -IB -c 'import runpy,subprocess; pin=subprocess.check_output(["git","-C","/opt/fc","rev-parse","HEAD"],text=True).strip(); print(runpy.run_path("tests/shield-worker.py")["catalog"](pin).decode())' > context/oma/data/catalog.json
printf 'aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa' > context/oma/BASE
```

Freeze this synthetic runner by digest, build the worker from context as above, and provision its reviewed digest locally. Use an isolated Docker daemon with cgroup v2 and no real jobs or credentials.

```sh
node tests/shield-worker-linux.mjs --synthetic "$synthetic_worker_digest"
```

This suite checks actual container settings, namespaces, private writable space, cache and filesystem denials, loopback isolation and the environment. It lowers the PID and memory ceilings for bounded enforcement tests and shortens the deadline for the cancellation probe. It then uses the real broker and disposable worker pair for fixed synthetic cases.

## Observed qualification

On 13 December 2026 UTC, a disposable ARM64 Linux 6.12.117 guest ran Docker 26.1.5 with cgroup v2, seccomp and no external adapter, host shares or virtual disk. A temporary guest-only registry supplied the base digest `sha256:849c0226a16ccde9533bf38574ecc4865bab612fa1ac948af728029fdfad9c0e`. The built synthetic worker digest was `sha256:fce85d11ad2a3284b63c19eb174ebcbb581b1ca3f3d733d6ed5bf2aa8be1310e`. These historical digests identify disposable fixtures. Never authorize them for real jobs.

Both UIDs passed effective namespace and mount checks. Private filesystem and environment probes found no writable shared cache or exposed credential channel. Forced exit, a shortened deadline, a 16-process ceiling and deliberate memory pressure under a 96 MiB ceiling behaved as expected. Subsequent containers began with fresh temporary storage. The normal invocation requested the full 8 GiB limit in a 6,656 MiB test guest. Only the smaller memory ceiling was tested under pressure. No containers or volumes remained.

The real broker passed 11 synthetic cases. Five independent replays took 1.82 to 2.16 seconds each, including a repeated identical proof around negative cases, a disproof, a merged-statement target and a step. Six cases went to review as intended. Altered target identity, a translation and a bundle were also held. The seven host-side Python tests passed on Darwin ARM64 with the same Lean revision. A first Linux run with missing .ir.sig files had incorrectly held valid proofs. Restoring those files fixed compilation. Image builds now compile the trusted guard before a job can start.

Deployment remains blocked. Qualify the actual immutable dependency closure with full Mathlib, representative memory and disk pressure, matched checker throughput, long-running cancellation and actual service recovery. Independently validate the deployment host's swap, telemetry, crash handling, daemon, keys and reviewer process. The guest test cannot rule out a privileged host, a compromised kernel or compiler, resource side channels or unauthorized logging outside the guest. Keep intake and release off pending those checks.
