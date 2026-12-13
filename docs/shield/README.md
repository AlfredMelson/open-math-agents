# Project Shield · disabled integration candidate

**Review only. No pilot or production activation.** Nothing in this branch provisions service bindings, a gateway, keys, an image, a pilot scope or a production database. Existing submissions are still public or subject to legacy disclosure. Never submit unpublished work to evaluate this branch. Use synthetic examples only.

[Contributor guide and FAQ](contributor.md) · [Protocol and design decisions](protocol.md) · [Recognition](recognition.md) · [Witness and recovery drills](custody.md) · [Verification](verification.md) · [Operating and migration guide](operations.md) · [Risks and privacy](assurance.md) · [Budgets](budget.md) · [Measurements](performance.md)

## Review the whole change

A public branch can become visible before its pull request exists. The existing site receives signed **plaintext** files, publishes manifest and receipt information and can queue work for the batch lane. Its chronological chain does not constitute a server signature. These are design observations, without a finding about any contributor's conduct.

This candidate separates trusted private intake from public verification jobs. It retains the catalogue, OpenSSH identity protocol components, normal lint and Lean acceptance checks, and existing credit authorities. It creates no mathematical commits, PRs or points. A signed receipt proves server admission. A scoped review can consider priority while checks continue. Publication is a separate, explicitly authorized public package with an opening and attribution. Landing in main and conferring discovery credit remain separate owner decisions.

```mermaid
sequenceDiagram
    participant C as Trusted CLI
    participant E as Site gateway
    participant S as Private Shield host
    participant D as Local durable DB
    participant W as Disposable checker
    participant R as Independent reviewers
    C->>E: Request signed public catalogue
    E->>S: Confirm reserved scopes
    S-->>C: Catalogue via gateway
    C->>C: Validate pins, check file, seal and save
    C->>E: SSH signed ciphertext
    E->>S: Forward fixed route
    S->>S: Confirm stable account, validate opening
    S->>D: Atomic receipt, object, job and journal
    D-->>S: Commit
    S-->>C: Signed receipt via gateway
    S->>W: One authenticated source file and public target
    W-->>S: Bounded outcome
    S->>D: Conditional completion for current attempt
    R->>S: Independent comparison and release signatures
    S->>D: Persist publication and attribution exactly once
    E->>S: Fetch public counts or authorized release
    Note over R,D: Priority evidence stays separate from publication
```

## Verification commands

From a clean checkout with Node 22.23.5 (or a compatible maintained runtime), OpenSSH, Python 3, Git and Bash. Only the browser and TypeScript checks require site dependencies. Use normal site data preparation for the full type check. The protected tests generate their own material. They neither contact GitHub nor use contributor credentials.

```sh
node --test tests/shield*.test.mjs
python3 -I tests/shield-worker.py --lean
node tests/shield-stress.mjs
node tools/shield/baseline.mjs
node tools/shield/benchmark.mjs
node tests/shield-browser.mjs
node_modules/.bin/tsc --noEmit --incremental false
```

The Python Lean test requires the pinned Lean and Lake tools on PATH and uses a small fixture. The browser test requires matching Playwright Chromium. It bundles the component with the installed site toolchain and mocks every request. Neither test runs a hosted worker. The separate Linux rehearsal in [verification.md](verification.md) requires an isolated, credential-free host. Use the site lockfile and an engine-compatible runtime for integration tests. Repeat relevant existing suites, particularly tests/test_oma.sh, tests/test_oma_batch.sh, tests/submit.test.mjs, tests/mainindex.test.mjs, tests/ledger*.test.mjs and tests/verdictcaller.test.mjs. Never use public Actions to check a real sealed job.

## Approval boundary

1. Review the CLI dispatch before legacy sending and the fixed public response surface. Check all overlapping CLI and problem-page branches immediately before integration.
2. Review immutable records, independent trust distribution, versioned target generation, replay, retention and current-key vs archived-key decisions. Inspect the witnessed restore process with a pre-withdrawal backup.
3. Compare real Lean outcomes and effective isolation in an authorized private environment. Confirm publication approvals represent actual independent evidence.
4. Reconcile all eligible earlier routes, including nested closure, with the existing recognition authority. Do not remove scopes or release backfills on an unresolved record.
5. Require the complete operational, performance, privacy, policy and independent sign-offs below before a pilot. Keep both switches closed until owners explicitly authorize otherwise.
