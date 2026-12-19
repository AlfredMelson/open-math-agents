// Regressions for: identical retries, receipt-interval uncertainty, batch submission identity,
// and attribution that must not depend on which submission is checked first or when.
import assert from 'node:assert/strict';
import test from 'node:test';
import { priorityWorld, h } from './fixtures/recognition-submission-priority-fixtures.mjs';
import { resolveSubmissionPriority } from '../lib/recognition/expansion/submission-priority.mjs';

const only = r => { assert.equal(r.status, 'complete-priority-review', r.reason); assert.equal(r.decisions.length, 1); return r.decisions[0]; };
const permutations = a => a.length < 2 ? [a] : a.flatMap((x, i) => permutations(a.filter((_, j) => i !== j)).map(p => [x, ...p]));
const same = h('same bytes');

test('identical retry keeps the original admission when the first copy was closed without a check', () => {
  const w = priorityWorld();
  const closed = w.entry({ label: 'closed', from: 30, artifactDigest: same, verification: 'unresolved' });
  const retry = w.entry({ label: 'retry', channel: 'site-receipt', from: 35, artifactDigest: same, checkedAt: 60 });
  for (const p of permutations([closed, retry])) {
    const d = only(w.review(p));
    assert.equal(d.status, 'priority-selected');
    assert.equal(d.selection.actorId, 'github:101');
    assert.equal(d.selection.admittedFrom, 30);
    assert.deepEqual(d.selection.verificationTimes, [60]);
    assert.equal(d.selection.admissionDigests.length, 2);
  }
});

test('a rival admitted between the original and the retry does not take the award', () => {
  const w = priorityWorld();
  const closed = w.entry({ label: 'closed', from: 30, artifactDigest: same, verification: 'unresolved' });
  const retry = w.entry({ label: 'retry', from: 35, artifactDigest: same, checkedAt: 90 });
  const rival = w.entry({ label: 'rival', channel: 'registered-branch', actorId: 'github:202', from: 32, checkedAt: 40 });
  // Before the retry is checked the rival is held, never provisionally selected.
  const early = w.entry({ label: 'retry', from: 35, artifactDigest: same, verification: 'unresolved' });
  assert.equal(only(w.review([closed, early, rival])).reason, 'earlier_or_tied_submission_unresolved');
  for (const p of permutations([closed, retry, rival])) assert.equal(only(w.review(p)).selection.actorId, 'github:101');
});

test('retry aliasing is limited to a missing check; unsettled entitlement, effect or a different actor still holds', () => {
  const w = priorityWorld();
  const retry = w.entry({ label: 'retry', from: 35, artifactDigest: same });
  for (const opts of [{ claimant: 'unresolved' }, { relationship: 'possible' }, { actorId: 'github:202' }]) {
    const closed = w.entry({ label: 'closed', from: 30, artifactDigest: same, verification: 'unresolved', ...opts });
    assert.equal(only(w.review([closed, retry])).reason, 'earlier_or_tied_submission_unresolved', JSON.stringify(opts));
  }
});

test('a check inside the receipt uncertainty interval is accepted and does not narrow the interval', () => {
  const w = priorityWorld();
  const d = only(w.review([w.entry({ from: 20, to: 50, checkedAt: 30 })]));
  assert.equal(d.status, 'priority-selected');
  assert.deepEqual([d.selection.admittedFrom, d.selection.admittedThrough], [20, 50]);
  assert.equal(w.review([w.entry({ from: 21, to: 50, checkedAt: 20 })]).reason, 'unbound_admission_or_verdict');
});

test('an uncertain receipt competes the same way whether it is checked early or late', () => {
  const w = priorityWorld();
  const rival = w.entry({ label: 'rival', actorId: 'github:202', from: 35, checkedAt: 36 });
  const outcomes = [30, 45, 90].map(checkedAt => only(w.review([w.entry({ label: 'wide', from: 20, to: 50, checkedAt }), rival])));
  for (const d of outcomes) assert.equal(d.reason, 'submission_order_ambiguous');
});

test('one batch revision may carry several targets; a conflicting receipt for one target still fails closed', () => {
  const w = priorityWorld();
  const batch = { sourceId: 'pr/180935', revisionDigest: h('batch revision') };
  const a = w.entry({ label: 'file a', ...batch, targetId: 'target-a', effectDigest: h('effect a') });
  const b = w.entry({ label: 'file b', ...batch, targetId: 'target-b', effectDigest: h('effect b') });
  const r = w.review([a, b]);
  assert.equal(r.status, 'complete-priority-review');
  assert.deepEqual(r.decisions.map(d => d.status), ['priority-selected', 'priority-selected']);
  const clash = w.entry({ label: 'file a again', ...batch, targetId: 'target-a', effectDigest: h('effect a') });
  assert.equal(w.review([a, clash]).reason, 'conflicting_source_revision_receipts');
});

// Seeded model of the requirement: nobody loses recognition because their work was checked later,
// needed a retry, or arrived through another channel.
const rng = seed => () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t ^= t + Math.imul(t ^ (t >>> 7), 61 | t); return ((t ^ (t >>> 14)) >>> 0) / 2 ** 32; };
const selections = r => r.status !== 'complete-priority-review' ? new Map() :
  new Map(r.decisions.filter(d => d.status === 'priority-selected').map(d => [d.effectDigest, d.selection.actorId]));
const summary = r => r.status !== 'complete-priority-review' ? r.reason :
  JSON.stringify(r.decisions.map(d => [d.effectDigest, d.status, d.reason, d.selection && [d.selection.actorId, d.selection.admittedFrom, d.selection.admittedThrough, d.selection.policyDigest]]));

test('seeded scenarios: check order, check timing and delivery order never change attribution', () => {
  const random = rng(228017), pick = a => a[Math.floor(random() * a.length)];
  const channels = ['github-pr', 'registered-branch', 'site-receipt'];
  const seen = new Map(), count = k => seen.set(k, (seen.get(k) ?? 0) + 1);
  for (let scenario = 0; scenario < 200; scenario++) {
    const w = priorityWorld({ policyChange: random() < 0.3 });
    // Bytes have an author, a verdict and an effect; any actor may submit (or copy) them.
    const bytes = ['x', 'y', 'z'].map(b => ({ b, author: pick(['101', '202']), verdict: pick(['verified', 'verified', 'invalid']), effect: pick(['e1', 'e2']) }));
    const specs = Array.from({ length: 2 + Math.floor(random() * 3) }, (_, i) => {
      const art = pick(bytes), actor = random() < 0.7 ? art.author : pick(['101', '202', '303']), from = 21 + Math.floor(random() * 50);
      return { label: `s${scenario}-${i}`, channel: pick(channels), actorId: 'github:' + actor,
        artifactDigest: h(`${scenario} ${art.b}`), effectDigest: h(`${scenario} ${art.effect}`), art, from, to: Math.min(80, from + Math.floor(random() * 9)),
        claimant: random() < 0.1 ? 'unresolved' : random() < 0.05 ? 'ineligible' : 'eligible',
        relationship: random() < 0.1 ? 'possible' : 'established', neverChecked: random() < 0.2,
        contextDigest: random() < 0.15 ? h('stale toolchain') : undefined };
    });
    const build = (checked, timing = s => s.from + 5) => specs.map(s => {
      const { art, neverChecked, ...opts } = s;
      return w.entry(checked(s) && !neverChecked ? { ...opts, verification: art.verdict, checkedAt: Math.min(100, timing(s)) } : { ...opts, verification: 'unresolved' });
    });
    const finalEntries = build(() => true), final = w.review(finalEntries), finalSel = selections(final);
    if (final.status !== 'complete-priority-review') count('cut:' + final.reason);
    else for (const d of final.decisions) count(d.status);
    for (const p of permutations(finalEntries)) assert.equal(summary(w.review(p)), summary(final), `scenario ${scenario}: delivery order`);
    assert.equal(summary(w.review(build(() => true, s => s.to + Math.floor(random() * 20)))), summary(final), `scenario ${scenario}: check timing`);
    for (let mask = 0; mask < 1 << specs.length; mask++) {
      const partial = w.review(build(s => mask & (1 << specs.indexOf(s))));
      for (const [effect, actor] of selections(partial))
        assert.equal(finalSel.get(effect), actor, `scenario ${scenario} mask ${mask}: provisional selection differs from final`);
    }
  }
  // The model must actually reach selections, holds and pending outcomes, not just fail closed everywhere.
  for (const k of ['priority-selected', 'held', 'pending']) assert.ok((seen.get(k) ?? 0) >= 10, `${k}: ${JSON.stringify([...seen])}`);
  console.log('priority fuzz outcomes', JSON.stringify(Object.fromEntries(seen)));
});

test('a later cut that finds an earlier identical copy of the selected submission needs no correction', async () => {
  const { comparePreviouslyRecordedPriority } = await import('../lib/recognition/expansion/submission-priority.mjs');
  const w = priorityWorld();
  const retry = w.entry({ label: 'retry', from: 35, artifactDigest: same });
  const before = only(w.review([retry]));
  const closed = w.entry({ label: 'closed', from: 30, artifactDigest: same, verification: 'unresolved' });
  const after = only(w.review([retry, closed]));
  assert.equal(after.selection.admittedFrom, 30);
  assert.deepEqual(comparePreviouslyRecordedPriority(before, after),
    { status: 'unchanged', reason: 'existing_priority_preserved_earlier_identical_admission', postingAuthorized: false,
      admittedFrom: 30, admittedThrough: 30, admissionDigests: after.selection.admissionDigests });
  assert.equal(after.selection.admissionDigests.length, 2);
  // A different beneficiary, a dropped recorded admission or a different policy still needs a correction.
  const rival = only(w.review([w.entry({ label: 'rival', actorId: 'github:202', from: 25 }), retry]));
  assert.equal(comparePreviouslyRecordedPriority(before, rival).reason, 'late_priority_evidence_requires_append_only_correction');
  const dropped = only(w.review([closed, w.entry({ label: 'other retry', channel: 'site-receipt', from: 40, artifactDigest: same })]));
  assert.equal(comparePreviouslyRecordedPriority(before, dropped).reason, 'late_priority_evidence_requires_append_only_correction');
  const p = priorityWorld({ policyChange: true });
  const lateRetry = p.entry({ label: 'retry', from: 55, artifactDigest: same }), earlyCopy = p.entry({ label: 'closed', from: 30, artifactDigest: same, verification: 'unresolved' });
  assert.equal(comparePreviouslyRecordedPriority(only(p.review([lateRetry])), only(p.review([lateRetry, earlyCopy]))).reason,
    'late_priority_evidence_requires_append_only_correction');
});

test('verification context: a check under an unaccepted toolchain is a missing check, never a verdict', () => {
  const w = priorityWorld(), stale = h('superseded toolchain context');
  const d = only(w.review([w.entry({ label: 'stale ok', contextDigest: stale })]));
  assert.equal(d.status, 'pending');
  // Earlier work checked under an old toolchain holds a faster rival rather than losing to it.
  const early = w.entry({ label: 'early', from: 30, contextDigest: stale });
  const rival = w.entry({ label: 'rival', actorId: 'github:202', from: 40 });
  assert.equal(only(w.review([early, rival])).reason, 'earlier_or_tied_submission_unresolved');
  // A stale "invalid" does not exclude; the accepted re-check decides.
  assert.equal(only(w.review([w.entry({ label: 'early', from: 30, verification: 'invalid', contextDigest: stale }), rival])).reason,
    'earlier_or_tied_submission_unresolved');
  // An old-toolchain check of the first copy is an alias of the accepted retry of the same bytes.
  const sel = only(w.review([w.entry({ label: 'closed', from: 30, artifactDigest: same, contextDigest: stale }),
    w.entry({ label: 'retry', from: 35, artifactDigest: same, checkedAt: 60 })])).selection;
  assert.equal(sel.admittedFrom, 30);
  assert.deepEqual(sel.verificationTimes, [60]);
  assert.deepEqual(sel.verificationContextDigests, w.verificationContexts);
});

test('verification context: accepted contexts must agree, and the binding is required', () => {
  const second = h('second accepted context'), w = priorityWorld();
  const config = { ...w.config, verificationContexts: [...w.verificationContexts, second].sort() };
  const run = entries => { const i = w.input(entries); return resolveSubmissionPriority(i.priorityInput, { ...i.priorityConfig, ...config, expectedCutDigest: i.priorityConfig.expectedCutDigest }); };
  const a = w.entry({ label: 'a', artifactDigest: same }), b = w.entry({ label: 'b', artifactDigest: same, from: 40, verification: 'invalid', contextDigest: second });
  assert.equal(run([a, b]).reason, 'contradictory_exact_artifact_verification');
  assert.equal(w.review([w.entry({ verdict: v => { v.contextDigest = null; } })]).reason, 'unbound_admission_or_verdict');
  assert.equal(w.review([w.entry({ verification: 'unresolved', verdict: v => { v.contextDigest = w.verificationContexts[0]; } })]).reason, 'unbound_admission_or_verdict');
  for (const verificationContexts of [[], undefined, ['not-a-digest']]) {
    const i = w.input([w.entry()]);
    assert.equal(resolveSubmissionPriority(i.priorityInput, { ...i.priorityConfig, verificationContexts }).reason, 'priority_authority_unresolved');
  }
});

test('a copier who resubmits the original bytes between the first copy and the retry does not take the award', () => {
  const w = priorityWorld();
  const closed = w.entry({ label: 'closed', from: 30, artifactDigest: same, verification: 'unresolved' });
  const copy = w.entry({ label: 'copy', channel: 'site-receipt', actorId: 'github:202', from: 32, artifactDigest: same, checkedAt: 33 });
  const retry = w.entry({ label: 'retry', from: 35, artifactDigest: same, checkedAt: 99 });
  for (const p of permutations([closed, copy, retry])) assert.equal(only(w.review(p)).selection.actorId, 'github:101');
  // Before the retry is checked the copier is held, not provisionally selected.
  assert.equal(only(w.review([closed, copy])).reason, 'earlier_or_tied_submission_unresolved');
});

test('a repository-evidence admission, signed by the github-pr authority, is accepted by the resolver unchanged', async () => {
  const { priorityAdmissionFromEvidence } = await import('../../../../../lib/recognition/implementation/repository-evidence.mjs');
  const w = priorityWorld(), c = w.config;
  const evidence = { pr: { number: 7, head: 'a'.repeat(40) }, artifact: { path: 'proofs/fixture-interval-cover.lean', sha256: h('pr bytes') },
    roles: { submitter: { providerAccountId: 'github:101' } }, provenance: { pullRequestDigest: h('pull receipt') },
    publication: { admittedFrom: '2026-11-30T09:00:00Z', admittedThrough: '2026-11-30T09:00:41Z' } };
  const body = priorityAdmissionFromEvidence(evidence, { repositoryId: c.repositoryId, scopeDigest: c.scopeDigest, claimDigest: w.claimDigest,
    clockDomain: { digest: c.clockDomainDigest, epoch: '2026-11-30T08:59:30Z' } });
  const fromEvidence = w.entry({ label: 'from evidence', admission: a => Object.assign(a, body) });
  const rival = w.entry({ label: 'rival', channel: 'site-receipt', actorId: 'github:202', from: 75, checkedAt: 76 });
  const d = only(w.review([rival, fromEvidence]));
  assert.equal(d.selection.actorId, 'github:101');
  assert.deepEqual([d.selection.admittedFrom, d.selection.admittedThrough], [30, 71]);
});

test('each decision reports why every competing admission won, lost or held', () => {
  const w = priorityWorld();
  const win = w.entry({ label: 'win', from: 30 });
  const late = w.entry({ label: 'late', actorId: 'github:202', from: 40 });
  const bad = w.entry({ label: 'bad', actorId: 'github:303', from: 25, verification: 'invalid' });
  const d = only(w.review([late, bad, win]));
  assert.equal(d.selection.actorId, 'github:101');
  assert.deepEqual(d.observationStatus.map(r => r.admissionDigest), d.observations);
  const by = Object.fromEntries(d.observationStatus.map(r => [r.admissionDigest, [r.status, r.verdictStatus, r.withdrawn]]));
  assert.deepEqual(by[w.review([win]).decisions[0].selection.admissionDigests[0]], ['eligible', 'verified', false]);
  assert.deepEqual(Object.values(by).sort(), [['eligible', 'verified', false], ['eligible', 'verified', false], ['excluded', 'invalid', false]].sort());
});

test('unchanged priority still returns the current interval and admissions', async () => {
  const { comparePreviouslyRecordedPriority } = await import('../lib/recognition/expansion/submission-priority.mjs');
  const w = priorityWorld(), d = only(w.review([w.entry({ from: 30 })]));
  const r = comparePreviouslyRecordedPriority(d, d);
  assert.equal(r.reason, 'existing_priority_preserved');
  assert.deepEqual([r.admittedFrom, r.admittedThrough, r.admissionDigests], [30, 30, d.selection.admissionDigests]);
});

test('withdrawal keeps the admission in the cut, excludes it, and never deletes history', async () => {
  const { comparePreviouslyRecordedPriority } = await import('../lib/recognition/expansion/submission-priority.mjs');
  const w = priorityWorld();
  const first = w.entry({ label: 'first', from: 30 }), rival = w.entry({ label: 'rival', actorId: 'github:202', from: 40 });
  const before = only(w.review([first, rival]));
  assert.equal(before.selection.actorId, 'github:101');
  const pulled = w.entry({ label: 'first', from: 30, withdrawnAt: 60 });
  for (const p of permutations([pulled, rival])) {
    const d = only(w.review(p));
    assert.equal(d.selection.actorId, 'github:202');
    assert.equal(d.observations.length, 2);
    assert.ok(d.observationStatus.some(r => r.withdrawn && r.status === 'excluded'));
  }
  // Booked priority moved, so the writer needs an append-only correction, not an overwrite.
  assert.equal(comparePreviouslyRecordedPriority(before, only(w.review([pulled, rival]))).reason, 'late_priority_evidence_requires_append_only_correction');
  // A withdrawn copy never acts as a retry alias for an identical later submission.
  const closed = w.entry({ label: 'closed', from: 30, artifactDigest: same, verification: 'unresolved', withdrawnAt: 32 });
  assert.equal(only(w.review([closed, w.entry({ label: 'retry', from: 35, artifactDigest: same })])).selection.admittedFrom, 35);
  // Only the submitting actor may withdraw; a bad, future or doubled withdrawal fails closed.
  assert.equal(w.review([w.entry({ label: 'x', withdrawnAt: 60, withdrawal: b => { b.actorId = 'github:202'; } })]).reason, 'unbound_admission_or_verdict');
  assert.equal(w.review([w.entry({ label: 'x', withdrawnAt: 101 })]).reason, 'unbound_admission_or_verdict');
  assert.equal(w.review([first, pulled]).reason, 'conflicting_exact_submission_assessments');
  // Withdrawing the only submission leaves nothing to select.
  assert.equal(only(w.review([pulled])).status, 'ineligible');
});
