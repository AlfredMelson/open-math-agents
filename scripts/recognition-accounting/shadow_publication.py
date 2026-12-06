"""Private Unix-socket accounting and incremental publication for local review."""

from contextlib import contextmanager
import hashlib
import importlib.util
import json
import os
from pathlib import Path
from shlex import quote as shell_quote
import subprocess


ROOT = Path(__file__).resolve().parents[2]
POLICY_PATH = ROOT / "lib/recognition/automated/policy.json"
SPEC = importlib.util.spec_from_file_location("shadow_publication_reconcile",
    ROOT / "scripts/recognition-remediation/publication_reconcile.py")
reconciler = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(reconciler)

WRITER = "lts_automated_points"
DELTA = "lts_recognition_delta"
READER = "lts_local_publication_reader"
OWNER = "lts_local_publication_owner"
DATABASE = "contribution_points_v1_shadow"
TOOLS = {"PATH": os.defpath, "LC_ALL": "C", "PGCONNECT_TIMEOUT": "2", "PGPASSFILE": "/dev/null"}
MIGRATIONS = (
    "029_contribution_points_v1.sql",
    "030_automated_contribution_points_shadow.sql",
    "031_recognition_projection_qualification.sql",
    "032_recognition_qualification_stop_controls.sql",
    "033_recognition_publication_snapshots_trc1.sql",
    "034_recognition_incremental_publication_shadow.sql",
    "035_recognition_shadow_release_recheck.sql",
    "037_recognition_unsettled_authorization_recovery.sql",
)


def quote(value):
    if value is None:
        return "null"
    return "'" + str(value).replace("'", "''") + "'"


class ShadowDatabase:
    def __init__(self, binary, path, *, strict_semantic=False):
        self.strict_semantic = strict_semantic
        self.binary = Path(binary).resolve(strict=True)
        self.path = Path(path).resolve(strict=True)
        if self.path.stat().st_uid != os.getuid() or self.path.stat().st_mode & 0o077:
            raise ValueError("Shadow database requires a private local scratch directory")
        self.data = self.path / "database"
        if self.data.exists():
            raise ValueError("Shadow database requires a fresh scratch directory")

    def invoke(self, tool, *args, timeout=15):
        return subprocess.run([self.binary / tool, *map(str, args)], check=True,
                              capture_output=True, text=True, env=TOOLS, timeout=timeout).stdout.strip()

    def psql(self, *args, user=OWNER, timeout=15):
        return self.invoke("psql", "-XqAt", "-h", self.path, "-U", user, "-d", DATABASE,
                           "-v", "ON_ERROR_STOP=1", *args, timeout=timeout)

    @contextmanager
    def running(self):
        self.invoke("initdb", "-D", self.data, "--no-locale", "--auth=trust", "-U", OWNER)
        self.invoke("pg_ctl", "-D", self.data, "-l", self.path / "database.log",
                    "-o", f"-h '' -k {shell_quote(str(self.path))}", "-w", "start")
        try:
            self.invoke("createdb", "-h", self.path, "-U", OWNER, DATABASE)
            strict = (
                "038_recognition_semantic_writer_shadow.sql",
                "039_recognition_semantic_frontier_edges_shadow.sql",
                "040_recognition_semantic_duplicates_shadow.sql",
                "041_recognition_mixed_policy_publication_shadow.sql",
                "042_recognition_checkpoint_restore_shadow.sql",
                "043_recognition_mathematical_journal_shadow.sql",
                "045_recognition_general_mathematical_policy_shadow.sql",
            ) if self.strict_semantic else ()
            for name in MIGRATIONS + strict:
                self.psql("-c", f"set {WRITER}.mode = 'shadow'",
                          "-f", ROOT / "supabase/pending-review" / name)
            self.psql("-c", f"create role {READER} login; grant lts_recognition_snapshot_reader to {READER}")
            yield self
        finally:
            self.invoke("pg_ctl", "-D", self.data, "-m", "immediate", "-w", "stop")

    def command(self, role, statement):
        return self.psql("-c", f"begin; set local role {role}; set local {WRITER}.mode='shadow'; {statement}; commit;")

    def call(self, role, namespace, function, args):
        return self.command(role, f"select {namespace}.{function}({','.join(map(quote, args))})")


class ShadowPublication:
    """Role-separated lab coordinator. Authenticate scorer provenance before calling the writer."""

    def __init__(self, db, manifest_digest, actor_ids, policy_path=POLICY_PATH, *, semantic_frontier_digest=None,
                 semantic_frontier_wire=None, additional_policy_paths=(), mathematical_policies=()):
        independent = reconciler.trc1.independent
        self.actors = frozenset(actor_ids)
        if not independent.SHA256.fullmatch(manifest_digest) or not self.actors or any(
            not isinstance(actor, str) or not independent.IDENTITY.fullmatch(actor) for actor in self.actors
        ):
            raise ValueError("Invalid shadow manifest or audience")
        e02_frontier = semantic_frontier_digest is not None
        if e02_frontier != (semantic_frontier_wire is not None) or db.strict_semantic != bool(e02_frontier or mathematical_policies):
            raise ValueError("The strict disposable writer requires approved E02 or mathematical custody")
        self.db = db
        self.manifest = manifest_digest
        self.policies = independent.local_policies(policy_path)
        self.policy_digest = next(iter(self.policies))[2]
        if self.policy_digest != hashlib.sha256(POLICY_PATH.read_bytes()).hexdigest():
            raise ValueError("Unexpected shadow policy bytes")
        if additional_policy_paths and not db.strict_semantic:
            raise ValueError("Mixed policy publication requires the strict disposable writer")
        for path in additional_policy_paths:
            self.policies.update(independent.local_policies(path))
        self.mathematical_policies = {}
        if mathematical_policies and not db.strict_semantic:
            raise ValueError("Mathematical policy requires the strict disposable writer")
        if len(mathematical_policies) > 15:
            raise ValueError("Too many mathematical policy registrations")
        for wire, approval in mathematical_policies:
            if not isinstance(wire, str) or len(wire.encode()) > 8192 or not independent.SHA256.fullmatch(approval):
                raise ValueError("Invalid mathematical policy authorization")
            contract = independent.exact_json(wire)
            digest = reconciler.digest(wire)
            schema = contract.get("schema")
            if schema not in {"lts.mathematical-valuation.v2", "lts.mathematical-valuation.v3"} or digest in self.mathematical_policies:
                raise ValueError("Invalid or duplicate mathematical policy")
            registration = ("register_general_mathematical_policy" if schema == "lts.mathematical-valuation.v3"
                            else "register_mathematical_policy")
            registered = self.db.call("lts_recognition_shadow_custodian", WRITER, registration, (wire, approval))
            if registered != digest:
                raise ValueError("Journal registered different mathematical policy bytes")
            self.mathematical_policies[digest] = (contract, approval)
            self.policies[(reconciler.MATHEMATICAL_POLICY, contract["revision"], digest,
                           reconciler.MATHEMATICAL_RULE)] = reconciler.ORDINARY_BANDS
        known = {(policy_id, revision) for policy_id, revision, _, _ in self.policies}
        self.policy_digests = {key[2] for key in self.policies}
        if len(known) != len(self.policies) or len(self.policies) > 16:
            raise ValueError("Publication requires bounded unambiguous policy revisions")
        members = json.dumps(sorted(self.actors), separators=(",", ":"))
        self.scope = reconciler.digest(f"local-shadow-publication:{self.manifest}:{self.policy_digest}:{members}")
        self.authority = reconciler.digest(f"disposable-local-custody:{self.scope}")
        self.floor = db.path / "minimum-publication-epoch"
        self.previous = None
        self.withdrawn = False
        self.epoch = int(self.control("advance_epoch", (self.scope, 1, self.authority)))
        self.save_floor(self.epoch)
        records = ",".join(f"({quote(policy_id)},{quote(revision)},{quote(digest)},"
                           f"{quote(rule)},{quote(band)},{minor})"
                           for (policy_id, revision, digest, rule), bands in self.policies.items()
                           if rule != reconciler.MATHEMATICAL_RULE
                           for band, minor in bands.items() if minor is not None)
        self.db.psql("-c", f"insert into {WRITER}.policies values {records}")
        if len(self.policy_digests) > 1:
            sealed = self.control("pin_publication_policies", (
                self.epoch, self.scope, self.policy_digest, json.dumps(sorted(self.policy_digests)), self.authority,
            ))
            if sealed != reconciler.policy_set_digest(self.policy_digest, self.policy_digests):
                raise ValueError("Published policy set differs from independently retained revisions")
        if semantic_frontier_digest is not None:
            self.activate_semantic_frontier(semantic_frontier_digest, semantic_frontier_wire)
        self.db.call("lts_recognition_shadow_custodian", "lts_recognition_shadow_control", "set_paused", (False,))

    def save_floor(self, value):
        temporary = self.floor.with_suffix(".tmp")
        with temporary.open("w") as stream:
            print(value, file=stream)
            stream.flush()
            os.fsync(stream.fileno())
        temporary.replace(self.floor)
        descriptor = os.open(self.floor.parent, os.O_RDONLY)
        try:
            os.fsync(descriptor)
        finally:
            os.close(descriptor)

    def control(self, function, args):
        return self.db.call("lts_recognition_snapshot_custodian", DELTA, function, args)

    def record_valuation(self, payload, digest, predecessor=None):
        value = reconciler.trc1.independent.exact_json(payload)
        if any(row["beneficiaryId"] not in self.actors for row in value["allocations"]):
            raise ValueError("Valuation extends outside the authorized review audience")
        return self.write("scorer", "record_valuation", (payload, digest, predecessor))

    def activate_semantic_frontier(self, frontier_digest, wire, *, policy_digest=None):
        selected = self.policy_digest if policy_digest is None else policy_digest
        if selected not in self.policy_digests:
            raise ValueError("Frontier policy is outside the publication scope")
        return int(self.db.call("lts_recognition_shadow_custodian", WRITER, "activate_verified_semantic_frontier",
                                (frontier_digest, selected, wire)))

    def bind_effect(self, result_digest, source_body, *, source_digest, identity_digest, accounting_digest,
                    scope_digest, accounting_issuer, frontier_digest):
        pinned = tuple(source_body[key] for key in ("baselineArtifactSha256", "candidateArtifactSha256", "workloadSha256",
                                                   "toolchainSha256", "protocolSha256"))
        return self.write("semantic", "bind_semantic_effect", (
            result_digest, *pinned, source_digest, identity_digest, accounting_digest, scope_digest, accounting_issuer,
            frontier_digest,
        ))

    def activate_mathematical_cut(self, wire, expected_digest):
        if not self.mathematical_policies:
            raise ValueError("No independently approved mathematical policy")
        return int(self.db.call("lts_recognition_shadow_custodian", WRITER, "activate_mathematical_cut",
                                (wire, expected_digest)))

    def activate_general_mathematical_cut(self, wire, expected_digest, achievements_wire, achievements_digest):
        if not self.mathematical_policies:
            raise ValueError("No independently approved mathematical policy")
        return int(self.db.call("lts_recognition_shadow_custodian", WRITER, "activate_general_mathematical_cut",
                                (wire, expected_digest, achievements_wire, achievements_digest)))

    def bind_mathematical_effect(self, result_digest, decision_digest, accounting_digest, accounting_issuer, cut_digest):
        return self.write("semantic", "bind_mathematical_effect", (
            result_digest, decision_digest, accounting_digest, accounting_issuer, cut_digest,
        ))

    def authorize(self, event, digest, coverage, overlap, expires_at, predecessor=None, *, evidence_digest):
        return self.write("accounting", "authorize_shadow",
                          (event, digest, evidence_digest, coverage, overlap, predecessor, expires_at))

    def apply(self, event):
        return self.write("runner", "apply_shadow", (event,))

    def write(self, role, function, args):
        result = json.loads(self.db.call(f"{WRITER}_{role}", WRITER, function, args))
        if result["earned"] is not False:
            raise ValueError("Unexpected shadow accounting outcome")
        return result

    def project(self, limit=500):
        return json.loads(self.db.call("lts_recognition_projector", "lts_recognition_projection", "apply_batch", (limit,)))

    def renew(self):
        if self.withdrawn:
            return False
        role = "lts_recognition_snapshot_reconciler"
        # The local review runs the full independent coverage census on every renewal.
        audit = self.db.call(role, DELTA, "audit_coverage", (self.epoch, self.scope, self.authority))
        if audit != "complete":
            self.withdraw()
            return False
        draft = json.loads(self.db.call("lts_recognition_snapshot_builder", DELTA, "prepare_cut",
                                        (self.epoch, self.scope, self.policy_digest)))
        if draft["status"] != "prepared":
            return False
        cut = draft["cut"]
        generation = cut["generation"]
        source, activity = map(json.loads, self.db.command(role, f"""
            select coalesce(jsonb_agg(r order by (r->>'sequence')::bigint), '[]'::jsonb)
            from {DELTA}.reconciliation_source({generation}) r;
            select coalesce(jsonb_agg(to_jsonb(a)), '[]'::jsonb) from {DELTA}.reconciliation_activity({generation}) a
        """).splitlines())
        try:
            receipt, activity_digest = reconciler.verify(cut, self.previous, source, activity, self.policies,
                                                         mathematical_policies=self.mathematical_policies)
            if any(row["beneficiary_id"] not in self.actors for row in activity):
                raise ValueError("Projected activity extends outside the review audience")
        except ValueError:
            self.withdraw()
            raise
        certified = self.db.call(role, DELTA, "certify_cut", (
            generation, cut["member_count"], cut["member_digest"], self.scope, self.policy_digest, activity_digest, receipt,
        ))
        published = self.db.command("lts_recognition_snapshot_publisher",
            f"select {DELTA}.publish_cut({generation}, {quote(receipt)}, {quote(self.authority)}, "
            "statement_timestamp() + interval '120 seconds')")
        if certified != "t" or published != "t":
            return False
        self.previous = cut
        return True

    def withdraw(self):
        if not self.withdrawn:
            self.withdrawn = True
            self.save_floor(self.epoch + 1)
            self.control("advance_epoch", (None, self.epoch + 1, self.authority))

    def read(self, function, args):
        if function not in {"leaderboard", "beneficiary_profile"} or (
            function == "beneficiary_profile" and (not args or args[0] not in self.actors)
        ):
            raise ValueError("Invalid local publication query")
        if self.withdrawn:
            return {"mode": "synthetic", "manifestDigest": self.manifest, "status": "unavailable", "earned": False}
        minimum = int(self.floor.read_text())
        sql = ",".join(map(quote, (self.scope, minimum, *args)))
        response = self.db.psql("-c", "begin read only; "
            f"set local {WRITER}.mode = 'shadow'; set local statement_timeout = '500ms'; "
            f"select {DELTA}.{function}({sql}); commit", user=READER, timeout=1.0)
        payload = json.loads(response)
        if self.withdrawn or minimum != int(self.floor.read_text()) or (payload.get("epoch") or minimum) < minimum:
            payload = {"status": "unavailable", "earned": False}
        if payload["earned"] is not False:
            raise ValueError("Native reader returned unexpected settlement")
        return {"mode": "synthetic", "manifestDigest": self.manifest, **payload}
