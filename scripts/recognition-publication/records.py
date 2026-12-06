"""Bound the native read contract to the reconciled PostgreSQL record cut."""

import base64
import hashlib
import hmac
from http.server import BaseHTTPRequestHandler
import json
from pathlib import Path
import re
import subprocess
import threading
from urllib.parse import parse_qs, urlsplit

ROOT = Path(__file__).resolve().parents[2]
MIGRATIONS = ROOT / "supabase/pending-review"
LEGACY_READ = MIGRATIONS / "036_recognition_public_record_read_shadow.sql"
MATHEMATICAL_READ = MIGRATIONS / "044_recognition_mathematical_public_read_shadow.sql"
STATUSES = {"recorded", "pending", "recognized", "held", "equivalent", "corrected", "superseded"}
IDENTIFIER = re.compile(r"[a-zA-Z0-9][a-zA-Z0-9_.:'-]{0,199}")
CURSOR = re.compile(r"[a-zA-Z0-9_-]{1,768}")


def encode(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


class RecordReader:
    def __init__(self, publication, records, reader_user, token, *, comparison_witnesses=None):
        self.publication = publication
        self.reader_user = reader_user
        self.token = token.encode()
        serialized = encode(records)
        if hashlib.sha256(serialized.encode()).hexdigest() != publication.manifest:
            raise ValueError("Record bytes do not match the authorized manifest")
        db = publication.db
        db.psql("-c", "set lts_automated_points.mode='shadow'", "-f", LEGACY_READ)
        args = (publication.scope, publication.policy_digest, encode(sorted(publication.actors)), serialized)
        action = "stage"
        if db.strict_semantic:
            db.psql("-c", "set lts_automated_points.mode='shadow'", "-f", MATHEMATICAL_READ)
            action = "stage_reconciled"
            args += (encode(comparison_witnesses or {}),)
        elif comparison_witnesses:
            raise ValueError("Mathematical records require strict reconciliation")
        staged = db.call("lts_recognition_snapshot_custodian", "lts_recognition_records", action, args)
        if staged != "t":
            raise ValueError("Expected initial immutable record scope")

    def cursor(self, query, epoch, generation, after):
        wire = encode([query, epoch, generation, after]).encode()
        digest = hmac.digest(self.token, wire, "sha256")
        return base64.urlsafe_b64encode(digest + wire).rstrip(b"=").decode()

    def parse_cursor(self, value, query):
        if value is None:
            return (None, None, None)
        if not CURSOR.fullmatch(value):
            raise ValueError("Invalid cursor")
        decoded = base64.urlsafe_b64decode(value + "=" * (-len(value) % 4))
        digest, wire = decoded[:32], decoded[32:]
        if not hmac.compare_digest(digest, hmac.digest(self.token, wire, "sha256")):
            raise ValueError("Unbound cursor")
        saved, epoch, generation, after = json.loads(wire)
        if saved != query or not all(type(v) is int and v > 0 for v in (epoch, generation)) or not IDENTIFIER.fullmatch(after):
            raise ValueError("Invalid scoped cursor")
        return (epoch, generation, after)

    def read(self, url):
        target = urlsplit(url)
        if target.scheme or target.netloc or target.path != "/recognition/v1/records" or target.fragment or len(url) > 1400:
            raise ValueError("Invalid record path")
        params = parse_qs(target.query, keep_blank_values=True, max_num_fields=6)
        if set(params) - {"view", "id", "limit", "q", "status", "cursor"} or any(len(v) != 1 for v in params.values()):
            raise ValueError("Invalid record query")
        args = {k: v[0] for k, v in params.items()}
        view, selector = args.get("view", "list"), args.get("id")
        query_text, status = args.get("q") or None, args.get("status") or None
        raw_limit = args.get("limit", "12")
        if not re.fullmatch(r"[1-9][0-9]?", raw_limit):
            raise ValueError("Invalid record page size")
        limit = int(raw_limit)
        if (view not in {"list", "work", "target", "contributor"} or (selector is None) != (view == "list")
                or (selector is not None and not IDENTIFIER.fullmatch(selector)) or limit > 20
                or (status and status not in STATUSES) or len(query_text or "") > 96
                or (view != "list" and (query_text or status))
                or (view == "work" and args.get("cursor"))):
            raise ValueError("Invalid record selector")
        query = [view, selector, limit, query_text, status]
        cursor = self.parse_cursor(args.get("cursor"), query)
        floor = int(self.publication.floor.read_text())
        params = (self.publication.scope, floor, *query, *cursor)
        quoted = ",".join("null" if v is None else "'" + str(v).replace("'", "''") + "'" for v in params)
        reply = json.loads(self.publication.db.psql("-c", "begin read only; "
            "set local lts_automated_points.mode='shadow'; set local statement_timeout='500ms'; "
            f"select lts_recognition_records.read_page({quoted}); commit",
            user=self.reader_user, timeout=1.0))
        if floor != int(self.publication.floor.read_text()):
            return 503, {"status": "unavailable"}
        if reply["status"] != "available":
            return {"unavailable": 503, "missing": 404, "stale_cursor": 409}[reply["status"]], reply
        epoch, generation = reply["epoch"], reply["generation"]
        mathematical_policies = reply.get("mathematicalPolicies")
        return 200, {
            "schema": "lts.recognition.public.v2" if mathematical_policies else "lts.recognition.public.v1",
            **({"mathematicalPolicies": mathematical_policies} if mathematical_policies else {}),
            "mode": "recognition",
            "cut": {"epoch": epoch, "generation": generation, "digest": reply["digest"], "expiresAt": reply["expiresAt"]},
            "records": reply["records"],
            "nextCursor": self.cursor(query, epoch, generation, reply["nextId"]) if reply["nextId"] else None,
        }


def handler(reader):
    pending = threading.BoundedSemaphore(2)

    class Handler(BaseHTTPRequestHandler):
        timeout = 2

        def log_message(self, *_):
            pass

        def reply(self, status, value):
            data = encode(value).encode()
            self.send_response(status)
            self.send_header("Content-Type", "application/json")
            self.send_header("Cache-Control", "private, no-store")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            try:
                self.wfile.write(data)
            except OSError:
                pass

        def do_GET(self):
            supplied = self.headers.get("Authorization", "").encode()
            if not hmac.compare_digest(supplied, b"Bearer " + reader.token):
                self.reply(403, {"status": "forbidden"})
                return
            if not pending.acquire(blocking=False):
                self.reply(503, {"status": "unavailable"})
                return
            try:
                try:
                    status, payload = reader.read(self.path)
                except (TypeError, ValueError):
                    status, payload = 400, {"status": "bad_query"}
                except (OSError, KeyError, subprocess.SubprocessError):
                    status, payload = 503, {"status": "unavailable"}
                self.reply(status, payload)
            finally:
                pending.release()

    return Handler
