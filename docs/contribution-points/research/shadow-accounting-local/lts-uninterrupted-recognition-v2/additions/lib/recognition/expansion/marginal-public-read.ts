// Native shape only; the database verifies the exact committed marginal row.
const actor = /^github:[1-9][0-9]{0,19}$/u;
const digest = /^[a-f0-9]{64}$/u;
export const marginalRule = "e01-marginal-cumulative-v1";
export function isMarginalRecord(record: Record<string, unknown>, rule: unknown): boolean {
  return (typeof record.id === "string" && record.id.startsWith("e01m:")) || rule === marginalRule;
}
export function validMarginalRecord(record: Record<string, unknown>, category: string, value: Record<string, unknown> | null,
 ids: ReadonlySet<string>, policies: ReadonlyMap<string,string>): boolean {
 if (!value || typeof record.id !== "string" || !/^e01m:[a-f0-9]{64}$/u.test(record.id) || category !== "E01" ||
    record.provenance !== "synthetic" || record.earned !== false || record.status !== "recognized" || record.accounting !== "disabled" ||
    value.ruleId !== marginalRule || value.band !== "marginal" || value.policyRevision !== "fixture-e01-marginal-v1" ||
    typeof value.policyDigest !== "string" || !digest.test(value.policyDigest) || policies.get(value.policyDigest) !== value.policyRevision ||
    typeof value.amountMinor !== "number" || !Number.isSafeInteger(value.amountMinor) || value.amountMinor <= 0 ||
    ids.size === 0 || [...ids].some(id => !actor.test(id) || BigInt(id.slice(7)) > BigInt("18446744073709551615")) ||
    !Array.isArray(value.allocations) || value.allocations.length !== ids.size) return false;
 const amount=value.amountMinor, ordered=[...ids].sort(), base=Math.floor(amount/ordered.length), rem=amount%ordered.length;
 return base>0 && value.allocations.every((share, i) => share && share.contributorId === ordered[i] && share.amountMinor === base+Number(i<rem));
}
