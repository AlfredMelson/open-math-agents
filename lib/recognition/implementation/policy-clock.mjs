import { factDigest, sha256, trustedFact } from "../automated/evaluate.mjs";

const scheduleKind = "recognition-policy-schedule";
const clockKind = "recognition-effective-time";
const digest = value => typeof value === "string" && /^[a-f0-9]{64}$/.test(value);
const ordinal = value => Number.isSafeInteger(value) && value > 0;
const shape = (value, fields) => value !== null && typeof value === "object" && !Array.isArray(value)
  && Object.keys(value).length === fields.length && fields.every(field => Object.hasOwn(value, field));
const held = reason => ({ status: "held", reason });

export function trustedTimedFact(receipt, kind, trust, at) {
  if (!trustedFact(receipt, kind, trust)) return false;
  const { validFrom, validThrough, revokedAt } = trust.get(receipt.issuer);
  return ordinal(validFrom) && ordinal(validThrough) && validFrom <= at && at <= validThrough
    && (revokedAt === null || (ordinal(revokedAt) && at < revokedAt));
}

function validIntervals(intervals) {
  return Array.isArray(intervals) && intervals.length > 0 && intervals.length <= 64
    && intervals.every((interval, index) => shape(interval, ["startsAt", "endsBefore", "policyDigest"])
      && ordinal(interval.startsAt) && ordinal(interval.endsBefore) && interval.startsAt < interval.endsBefore
      && digest(interval.policyDigest) && (index === 0 || intervals[index - 1].endsBefore <= interval.startsAt));
}

/** The schedule and current authority ordinal are operator configuration, never submission fields. */
export function selectEffectivePolicy({ source, clock } = {}, { schedule, scheduleDigest, trust = new Map(), asOf } = {}) {
  const definition = schedule?.body;
  if (!ordinal(asOf) || !shape(definition, ["anchor", "intervals"])
      || [scheduleKind, clockKind].includes(definition.anchor) || typeof definition.anchor !== "string"
      || !digest(scheduleDigest) || !trustedTimedFact(schedule, scheduleKind, trust, asOf)
      || factDigest(schedule) !== scheduleDigest || !validIntervals(definition.intervals)) {
    return held("effective_policy_schedule_unresolved");
  }

  const observation = clock?.body;
  if (!shape(observation, ["scheduleDigest", "subjectDigest", "anchor", "ordinal"])
      || observation.anchor !== definition.anchor || observation.scheduleDigest !== scheduleDigest
      || !ordinal(observation.ordinal) || observation.ordinal > asOf
      || !trustedTimedFact(source, definition.anchor, trust, asOf) || observation.subjectDigest !== factDigest(source)
      || !trustedTimedFact(clock, clockKind, trust, asOf)
      || (Object.hasOwn(source.body ?? {}, "ordinal") && source.body.ordinal !== observation.ordinal)) {
    return held("effective_time_anchor_unresolved");
  }

  const keys = [schedule, source, clock].map(receipt => trust.get(receipt.issuer).publicKey);
  if (keys.some((key, index) => keys.slice(0, index).some(previous => key.equals(previous)))) {
    return held("effective_time_authorities_not_independent");
  }

  const { ordinal: effectiveOrdinal } = observation;
  const interval = definition.intervals.find(({ startsAt, endsBefore }) => startsAt <= effectiveOrdinal
    && effectiveOrdinal < endsBefore);
  if (!interval) return held("effective_policy_window_missing");

  const { policyDigest } = interval;
  const decisionDigest = sha256(JSON.stringify(["lts.recognition-effective-policy.v1", scheduleDigest,
    observation.subjectDigest, factDigest(clock), policyDigest, effectiveOrdinal]));
  return { status: "selected", policyDigest, ordinal: effectiveOrdinal, decisionDigest };
}
