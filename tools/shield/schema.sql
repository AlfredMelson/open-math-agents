PRAGMA recursive_triggers=ON;
PRAGMA foreign_keys=ON;
PRAGMA busy_timeout=15000;
PRAGMA journal_mode=WAL;
PRAGMA synchronous=FULL;
PRAGMA fullfsync=ON;
PRAGMA secure_delete=ON;
-- Amortize checkpoints across bursts (~16 MiB at 4 KiB pages). WAL
-- commits still sync individually. Long-lived readers can pin more pages.
PRAGMA wal_autocheckpoint=4096;

CREATE TABLE IF NOT EXISTS catalogs (hash TEXT PRIMARY KEY, body TEXT NOT NULL) STRICT;
CREATE TABLE IF NOT EXISTS receipts (
 seq INTEGER PRIMARY KEY, id TEXT NOT NULL UNIQUE, rid TEXT NOT NULL UNIQUE,
 account TEXT NOT NULL, received INTEGER NOT NULL, catalog TEXT NOT NULL REFERENCES catalogs(hash),
 problem TEXT, scope TEXT NOT NULL, fingerprint TEXT NOT NULL, bytes INTEGER NOT NULL CHECK(bytes>0),
 receipt TEXT NOT NULL, leaf TEXT NOT NULL UNIQUE, chain TEXT NOT NULL UNIQUE,
 CHECK(seq>0 AND length(id)=64 AND length(chain)=64 AND length(leaf)=64),
 CHECK(json_extract(receipt,'$.id')=id AND json_extract(receipt,'$.seq')=seq
    AND json_extract(receipt,'$.account')=account AND json_extract(receipt,'$.received')=received)
) STRICT;
CREATE INDEX IF NOT EXISTS owner_history ON receipts(account,seq);
CREATE INDEX IF NOT EXISTS owner_limit ON receipts(account,received,bytes);
CREATE INDEX IF NOT EXISTS site_limit ON receipts(received,bytes);
CREATE INDEX IF NOT EXISTS identical ON receipts(fingerprint);
CREATE INDEX IF NOT EXISTS by_scope ON receipts(scope,seq);
CREATE INDEX IF NOT EXISTS by_problem ON receipts(problem);
CREATE TABLE IF NOT EXISTS objects (
 id TEXT PRIMARY KEY REFERENCES receipts(id), envelope TEXT NOT NULL,
 CHECK(json_extract(envelope,'$.id')=id)
) STRICT;
CREATE TABLE IF NOT EXISTS jobs (
 id TEXT PRIMARY KEY REFERENCES receipts(id),
 state TEXT NOT NULL CHECK(state IN ('queued','checking','retry','review','invalid','verified','withdrawn','published')),
 token TEXT UNIQUE, until_ms INTEGER NOT NULL DEFAULT 0, tries INTEGER NOT NULL DEFAULT 0,
 changed INTEGER NOT NULL, evidence TEXT,
 CHECK((state='checking')=(token IS NOT NULL)),
 CHECK(state NOT IN ('verified','published') OR evidence IS NOT NULL)
) STRICT;
CREATE INDEX IF NOT EXISTS runnable ON jobs(state,until_ms);
CREATE TABLE IF NOT EXISTS events (
 serial INTEGER PRIMARY KEY, id TEXT NOT NULL REFERENCES receipts(id), at INTEGER NOT NULL, state TEXT NOT NULL, attempt TEXT, evidence TEXT
) STRICT;
CREATE INDEX IF NOT EXISTS event_history ON events(id,serial);
CREATE TABLE IF NOT EXISTS nonces (nonce TEXT PRIMARY KEY, expires INTEGER NOT NULL) STRICT;
CREATE INDEX IF NOT EXISTS expiry ON nonces(expires);
CREATE TABLE IF NOT EXISTS releases (
 id TEXT PRIMARY KEY REFERENCES receipts(id), authorization TEXT NOT NULL, released INTEGER NOT NULL
) STRICT;
CREATE TABLE IF NOT EXISTS reviews (
 id TEXT NOT NULL REFERENCES receipts(id), decision TEXT PRIMARY KEY
) STRICT;
CREATE TABLE IF NOT EXISTS expired (
 id TEXT PRIMARY KEY REFERENCES receipts(id), at INTEGER NOT NULL
) STRICT;
CREATE TRIGGER IF NOT EXISTS receipt_order BEFORE INSERT ON receipts BEGIN
 SELECT RAISE(ABORT,'sequence') WHERE NEW.seq != COALESCE((SELECT MAX(seq) FROM receipts),0)+1 OR
 NEW.received < COALESCE((SELECT received FROM receipts ORDER BY seq DESC LIMIT 1),0);
END;
CREATE TRIGGER IF NOT EXISTS start_job BEFORE INSERT ON jobs BEGIN
 SELECT RAISE(ABORT,'missing object') WHERE NEW.state!='queued' OR NOT EXISTS(SELECT 1 FROM objects WHERE id=NEW.id);
END;
CREATE TRIGGER IF NOT EXISTS job_transition BEFORE UPDATE ON jobs BEGIN
 SELECT RAISE(ABORT,'transition') WHERE OLD.id!=NEW.id OR NOT (
  (OLD.state IN ('queued','checking','retry') AND NEW.state IN ('checking','review')) OR
  (OLD.state='checking' AND NEW.state IN ('verified','invalid','retry')) OR
  (OLD.state='review' AND NEW.state IN ('retry','invalid')) OR
  (OLD.state IN ('queued','checking','retry','review','verified') AND NEW.state='withdrawn') OR
  (OLD.state='verified' AND NEW.state='published' AND EXISTS(SELECT 1 FROM releases WHERE id=NEW.id))
 );
END;
CREATE TRIGGER IF NOT EXISTS log_start AFTER INSERT ON jobs BEGIN
 INSERT INTO events(id,at,state) VALUES(NEW.id,NEW.changed,NEW.state);
END;
CREATE TRIGGER IF NOT EXISTS log_change AFTER UPDATE ON jobs BEGIN
 INSERT INTO events(id,at,state,attempt,evidence) VALUES(NEW.id,NEW.changed,NEW.state,COALESCE(NEW.token,OLD.token),NEW.evidence);
END;
CREATE TRIGGER IF NOT EXISTS release_verified BEFORE INSERT ON releases BEGIN
 SELECT RAISE(ABORT,'unverified') WHERE NOT EXISTS(SELECT 1 FROM jobs WHERE id=NEW.id AND state='verified');
END;
CREATE TRIGGER IF NOT EXISTS remove_object BEFORE DELETE ON objects BEGIN
 SELECT RAISE(ABORT,'retained') WHERE NOT EXISTS(SELECT 1 FROM expired WHERE id=OLD.id)
   OR NOT EXISTS(SELECT 1 FROM jobs WHERE id=OLD.id AND state IN ('invalid','withdrawn'));
END;
-- Workflow-authenticated, public ledger projections only. Never infer admission time from these.
CREATE TABLE IF NOT EXISTS legacy_holds (hash TEXT PRIMARY KEY, problem TEXT NOT NULL, entry TEXT NOT NULL, observed INTEGER NOT NULL) STRICT;
CREATE INDEX IF NOT EXISTS hold_scope ON legacy_holds(problem);
CREATE INDEX IF NOT EXISTS hold_pr ON legacy_holds(json_extract(entry,'$.pr'));
CREATE TABLE IF NOT EXISTS identity (singleton INTEGER PRIMARY KEY CHECK(singleton=1), index_digest TEXT NOT NULL, root TEXT NOT NULL) STRICT;
CREATE TABLE IF NOT EXISTS requests (
 id TEXT NOT NULL REFERENCES receipts(id), action TEXT NOT NULL CHECK(action IN ('submit','withdraw')),
 signed_digest TEXT NOT NULL, PRIMARY KEY (id,action)
) STRICT;
