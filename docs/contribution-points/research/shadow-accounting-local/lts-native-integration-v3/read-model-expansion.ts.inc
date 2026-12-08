// Synthetic expansion read contract. The server verifies exact journal membership.
export const expansionCategoryIds = ["A02","A05","A07","A08","A09","A10","A11","B01","B02","B03","B04","B05","B06","B07","C01","C03","C04","C05","C06","C08","D01","D02","D03","D04","D05","D06","D07","D08","D09","D10","E01","E03","E04","E05","E06","F01","F02","F03","F04","F05","F06","F07","F08","F09","F10"] as const;
const expansionCategories = new Set<string>(expansionCategoryIds);
const expansionWorkId = /^expanded:[a-f0-9]{64}$/u;
const expansionActor = /^github:[1-9][0-9]{0,19}$/u;
const expansionRevision = /^[a-z0-9][a-z0-9.-]{0,79}$/u;
const expansionDigest = /^[a-f0-9]{64}$/u;
export type ExpansionPolicy = { revision: string; digest: string };
export function isExpansionRecord(record: Record<string, unknown>, rule: unknown): boolean {
  return (typeof record.id === "string" && record.id.startsWith("expanded:")) ||
    (typeof rule === "string" && rule.startsWith("expansion-"));
}
export function validExpansionRecord(record: Record<string, unknown>, category: string, value: Record<string, unknown> | null,
  ids: ReadonlySet<string>, policies: ReadonlyMap<string,string>): boolean {
  if (typeof record.id !== "string" || !expansionWorkId.test(record.id) || !expansionCategories.has(category) ||
      record.provenance !== "synthetic" || record.earned !== false ||
      [...ids].some(id => !expansionActor.test(id) || BigInt(id.slice(7)) > BigInt("18446744073709551615"))) return false;
  if (!policies.size) return false;
  if (value === null) return ["recorded","pending","held","equivalent"].includes(String(record.status)) &&
    ["disabled","unresolved","held","equivalent"].includes(String(record.accounting));
  return ((record.status === "recognized" && record.accounting === "disabled") ||
      (record.status === "corrected" && record.accounting === "corrected")) &&
    value.ruleId === "expansion-" + category.toLowerCase() + "-v1" &&
    typeof value.policyRevision === "string" && expansionRevision.test(value.policyRevision) &&
    typeof value.policyDigest === "string" && expansionDigest.test(value.policyDigest) &&
    policies.get(value.policyDigest) === value.policyRevision &&
    Array.isArray(value.allocations) && value.allocations.length === ids.size;
}
