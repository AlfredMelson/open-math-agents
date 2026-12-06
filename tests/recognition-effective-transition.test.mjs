import assert from "node:assert/strict";
import { generateKeyPairSync } from "node:crypto";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import test from "node:test";

import { factDigest, sha256, signedFact } from "../lib/recognition/automated/evaluate.mjs";
import { resolveLegacyTransition } from "../lib/recognition/implementation/legacy-transition.mjs";
import { selectEffectivePolicy } from "../lib/recognition/implementation/policy-clock.mjs";

const sourceKind = "recognition-eligible-event";
const scheduleKind = "recognition-policy-schedule";
const clockKind = "recognition-effective-time";
const cutKind = "recognition-legacy-transition-cut";
const original = sha256("legacy earned fixture");
const protectedPolicy = sha256("legacy protected fixture");
const first = sha256("first prospective fixture");
const second = sha256("second prospective fixture");
const routes = ["batch", "closure", "helper", "ordinary", "receipt", "step"];
const bands = new Map([[first, 300], [second, 1000]]);
const share = amountMinor => [{ beneficiaryId: "github:10", amountMinor }];

function world() {
  const trust = new Map();
  const privateKeys = new Map();
  for (const kind of [sourceKind, scheduleKind, clockKind, cutKind]) {
    const { publicKey, privateKey } = generateKeyPairSync("ed25519");
    const issuer = `fixture:${kind}`;
    trust.set(issuer, { kind, publicKey, validFrom: 1, validThrough: 500, revokedAt: null });
    privateKeys.set(kind, privateKey);
  }
  const sign = (kind, body) => signedFact(`fixture:${kind}`, kind, body, privateKeys.get(kind));
  const intervals = [{ startsAt: 100, endsBefore: 150, policyDigest: first },
    { startsAt: 150, endsBefore: 300, policyDigest: second }];
  const schedule = sign(scheduleKind, { anchor: sourceKind, intervals });
  const scheduleDigest = factDigest(schedule);
  const scopeDigest = sha256("fixed test scope");
  const coverageDigest = sha256("independent exact route inventory");
  const makeClaim = (effectId, route, ordinal) =>
    sign(sourceKind, { effectId, route, ordinal, artifactDigest: sha256(`fixture:${effectId}`) });
  const clockFor = (source, selectedScheduleDigest = scheduleDigest) =>
    sign(clockKind, { scheduleDigest: selectedScheduleDigest, subjectDigest: factDigest(source),
      anchor: sourceKind, ordinal: source.body.ordinal });

  const events = {
    earned: makeClaim("earned", "ordinary", 3),
    batch: makeClaim("batch", "batch", 64),
    closure: makeClaim("closure", "closure", 93),
    incomplete: makeClaim("incomplete", "helper", 92),
    ordinary: makeClaim("ordinary", "ordinary", 85),
    receipt: makeClaim("receipt", "receipt", 90),
    step: makeClaim("step", "step", 86),
    newEarly: makeClaim("new-early", "receipt", 100),
    newLate: makeClaim("new-late", "ordinary", 150),
  };
  const entry = (effectId, state, policyDigest, allocations) => {
    const source = events[effectId];
    return { effectId, state, policyDigest, allocations, route: source.body.route, sourceDigest: factDigest(source) };
  };
  const inventory = [
    entry("batch", "outstanding", protectedPolicy, share(600)),
    entry("closure", "outstanding", protectedPolicy, share(100)),
    entry("earned", "earned", original,
      [{ beneficiaryId: "github:10", amountMinor: 1800 }, { beneficiaryId: "github:20", amountMinor: 900 }]),
    entry("incomplete", "outstanding", protectedPolicy, null),
    entry("ordinary", "outstanding", protectedPolicy, share(1200)),
    entry("receipt", "outstanding", protectedPolicy, share(800)),
    entry("step", "outstanding", protectedPolicy, share(500)),
  ];
  const cut = sign(cutKind, { scopeDigest, coverageDigest, scheduleDigest, cutOrdinal: 100, routes, inventory });
  return { sign, schedule, events, clockFor, makeClaim, inventory,
    config: { schedule, scheduleDigest, asOf: 205, trust, cut, cutDigest: factDigest(cut),
      scopeDigest, coverageDigest, routes } };
}

test("effective policy follows the independently timestamped anchor across late delivery, not the current version", () => {
  const { config, makeClaim, clockFor } = world();
  for (const [ordinal, expected] of [[100, first], [149, first], [150, second], [199, second]]) {
    const source = makeClaim("boundary", "receipt", ordinal);
    const packet = { source, clock: clockFor(source) };
    const accepted = selectEffectivePolicy(packet, config);
    assert.equal(accepted.status, "selected");
    assert.equal(accepted.policyDigest, expected);
    assert.equal(accepted.ordinal, ordinal);
    assert.deepEqual(selectEffectivePolicy(packet, { ...config, asOf: 400 }), accepted);
  }
  const source = makeClaim("gap", "receipt", 99);
  assert.equal(selectEffectivePolicy({ source, clock: clockFor(source) }, config).reason, "effective_policy_window_missing");
});

test("future, relabeled, incorrectly signed or ambiguously scheduled evidence cannot select a policy", () => {
  const { config, sign, clockFor, events } = world();
  const source = events.newEarly;
  const clock = clockFor(source);
  const timeWire = { source, clock };
  assert.equal(selectEffectivePolicy(timeWire, { ...config, asOf: 99 }).reason, "effective_time_anchor_unresolved");
  assert.equal(selectEffectivePolicy({ source: events.newLate, clock }, config).reason, "effective_time_anchor_unresolved");
  assert.equal(selectEffectivePolicy({
    source, clock: sign(clockKind, { ...clock.body, ordinal: 150 }),
  }, config).reason, "effective_time_anchor_unresolved");
  assert.equal(selectEffectivePolicy({ source, clock: { ...clock, body: { ...clock.body, ordinal: 150 } } },
    config).status, "held");
  const fork = sign(scheduleKind, { ...config.schedule.body,
    intervals: [{ startsAt: 100, endsBefore: 155, policyDigest: first },
      { startsAt: 150, endsBefore: 300, policyDigest: second }] });
  assert.equal(selectEffectivePolicy(timeWire, { ...config, schedule: fork }).reason,
    "effective_policy_schedule_unresolved");
  assert.equal(selectEffectivePolicy(timeWire, { ...config, schedule: fork, scheduleDigest: factDigest(fork) }).reason,
    "effective_policy_schedule_unresolved");
  const replacement = sign(scheduleKind, { ...config.schedule.body, intervals: config.schedule.body.intervals.slice(1) });
  assert.equal(selectEffectivePolicy(timeWire, {
    ...config, schedule: replacement, scheduleDigest: factDigest(replacement),
  }).reason, "effective_time_anchor_unresolved");
  const revoked = new Map(config.trust);
  revoked.set(clock.issuer, { ...revoked.get(clock.issuer), revokedAt: 200 });
  assert.equal(selectEffectivePolicy(timeWire, { ...config, trust: revoked }).status, "held");
});

test("renaming a clock signer does not establish independent authority", () => {
  const { config, events } = world();
  const { publicKey, privateKey } = generateKeyPairSync("ed25519");
  const grant = { publicKey, validFrom: 1, validThrough: 500, revokedAt: null };
  config.trust.set("fixture:disguised-clock", { ...grant, kind: clockKind });
  config.trust.set("fixture:disguised-event", { ...grant, kind: sourceKind });
  const source = signedFact("fixture:disguised-event", sourceKind, events.newEarly.body, privateKey);
  const clock = signedFact("fixture:disguised-clock", clockKind, {
    scheduleDigest: config.scheduleDigest, subjectDigest: factDigest(source), anchor: sourceKind, ordinal: 100,
  }, privateKey);
  assert.equal(selectEffectivePolicy({ source, clock }, config).reason, "effective_time_authorities_not_independent");
});

test("protected liabilities require exact original admission and complete authenticated route coverage", () => {
  const { config, events, makeClaim, clockFor } = world();
  for (const key of ["batch", "closure", "ordinary", "receipt", "step"]) {
    const source = events[key];
    const intent = resolveLegacyTransition({ source }, config);
    assert.equal(intent.regime, "legacy-protected");
    assert.equal(intent.policyDigest, protectedPolicy);
    assert.deepEqual(resolveLegacyTransition({ source }, { ...config, asOf: 300 }), intent);
  }
  const relabeled = makeClaim("receipt", "ordinary", 90);
  assert.equal(resolveLegacyTransition({ source: relabeled }, config).reason, "protected_source_mismatch");
  const unrecorded = makeClaim("uncertain", "receipt", 99);
  assert.equal(resolveLegacyTransition({ source: unrecorded, clock: clockFor(unrecorded) }, config).reason,
    "pre_cut_admission_unresolved");
  assert.equal(resolveLegacyTransition({ source: events.incomplete }, config).reason, "protected_entitlement_unresolved");
  assert.equal(resolveLegacyTransition({ source: events.newEarly }, { ...config, routes: routes.slice(1) }).reason,
    "legacy_cut_or_coverage_unresolved");
  const late = resolveLegacyTransition({ source: events.newLate, clock: clockFor(events.newLate) }, config);
  assert.equal(late.policyDigest, second);
  assert.equal(late.earned, false);
  assert.equal(late.allocations, null);
});

function transaction(db, work) {
  db.exec("BEGIN IMMEDIATE");
  try {
    const result = work();
    db.exec("COMMIT");
    return result;
  } catch (error) {
    db.exec("ROLLBACK");
    throw error;
  }
}

// Rehearsal of the final lock and journal boundary. New amounts come exclusively from the synthetic policy table.
function apply(db, intent, writer, epoch, ready = true, abortBeforeOutbox = false) {
  return transaction(db, () => {
    if (db.prepare("SELECT epoch FROM fence").get().epoch !== epoch) return "stale-fence";
    if (!(epoch === 1 ? ["legacy"] : ["drainer", "new"]).includes(writer)) return "writer-fenced";
    if (intent.status !== "selected" || !ready) return "held";
    const prospective = intent.regime === "prospective";
    if (prospective !== (writer === "new")) return "wrong-regime";
    const prior = db.prepare("SELECT decision, opening FROM pools WHERE effect = ?").get(intent.effectId);
    if (prior) return prior.decision === intent.decisionDigest
      ? (prior.opening ? "opening-replay" : "replay") : "held";
    const allocations = prospective ? share(bands.get(intent.policyDigest)) : intent.allocations;
    db.prepare("INSERT INTO pools VALUES (?, ?, ?, ?, 0)").run(
      intent.effectId, intent.policyDigest, intent.decisionDigest, JSON.stringify(allocations),
    );
    if (abortBeforeOutbox) throw new Error("fixture interrupted before outbox");
    db.prepare("INSERT INTO outbox VALUES (?, ?)").run(intent.effectId, intent.decisionDigest);
    return "recorded";
  });
}

test("durable cutover preserves opening and unpaid obligations and reconciles two prospective revisions", t => {
  const path = mkdtempSync(join(tmpdir(), "lts-policy-transition-"));
  const db = new DatabaseSync(join(path, "shadow.sqlite"));
  const racing = new DatabaseSync(join(path, "shadow.sqlite"));
  t.after(() => {
    racing.close();
    db.close();
    rmSync(path, { recursive: true, force: true });
  });
  db.exec(`
    PRAGMA journal_mode = WAL;
    CREATE TABLE fence (epoch INTEGER NOT NULL);
    INSERT INTO fence VALUES (1);
    CREATE TABLE pools (effect TEXT PRIMARY KEY, policy TEXT NOT NULL, decision TEXT NOT NULL, allocations TEXT NOT NULL, opening INTEGER NOT NULL);
    CREATE TABLE outbox (effect TEXT PRIMARY KEY REFERENCES pools(effect), decision TEXT NOT NULL);
  `);
  const { config, events, clockFor, inventory } = world();
  const intent = key => resolveLegacyTransition({ source: events[key], clock: clockFor(events[key]) }, config);
  const opening = intent("earned");
  db.prepare("INSERT INTO pools VALUES (?, ?, ?, ?, 1)").run(
    opening.effectId, opening.policyDigest, opening.decisionDigest, JSON.stringify(opening.allocations),
  );

  // Two physical connections contend for the same final write boundary.
  transaction(db, () => {
    assert.throws(() => apply(racing, intent("receipt"), "legacy", 1), /database is locked/);
    db.exec("UPDATE fence SET epoch = 2 WHERE epoch = 1");
  });
  assert.equal(apply(racing, intent("receipt"), "legacy", 1), "stale-fence");
  assert.equal(apply(racing, intent("receipt"), "legacy", 2), "writer-fenced");
  assert.equal(apply(db, opening, "drainer", 2), "opening-replay");
  assert.equal(apply(db, intent("receipt"), "new", 2), "wrong-regime");
  assert.equal(apply(db, intent("receipt"), "drainer", 2), "recorded");
  assert.equal(apply(db, intent("receipt"), "drainer", 2), "replay");
  assert.equal(apply(db, intent("step"), "drainer", 2), "recorded");
  assert.equal(apply(db, intent("closure"), "drainer", 2, false), "held");
  assert.equal(apply(db, intent("incomplete"), "drainer", 2), "held");

  assert.throws(() => apply(db, intent("newEarly"), "new", 2, true, true), /interrupted/);
  assert.equal(db.prepare("SELECT count(*) AS n FROM pools WHERE effect = 'new-early'").get().n, 0);
  assert.equal(apply(db, intent("newEarly"), "new", 2), "recorded");
  assert.equal(apply(db, intent("newLate"), "new", 2), "recorded");
  assert.deepEqual(db.prepare("SELECT effect FROM outbox ORDER BY effect").all().map(row => row.effect),
    ["new-early", "new-late", "receipt", "step"]);

  const rows = db.prepare("SELECT effect, policy, allocations FROM pools ORDER BY effect").all();
  const stillOutstanding = inventory.filter(row => row.state === "outstanding"
    && !rows.some(posted => posted.effect === row.effectId)).map(row => row.effectId);
  assert.deepEqual(stillOutstanding, ["batch", "closure", "incomplete", "ordinary"]);
  const totals = new Map(db.prepare(`
    SELECT policy, SUM(json_extract(shares.value, '$.amountMinor')) AS total
    FROM pools, json_each(pools.allocations) AS shares GROUP BY policy
  `).all().map(row => [row.policy, row.total]));
  assert.deepEqual(totals, new Map([[original, 2700], [first, 300], [second, 1000], [protectedPolicy, 1300]]));
});
