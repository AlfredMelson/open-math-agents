export const statusLabels = {
  recorded: "Evidence recorded",
  pending: "Pending review",
  recognized: "Recognized",
  held: "Accounting held",
  equivalent: "Equivalent prior recognition",
  corrected: "Correction recorded",
  superseded: "Superseded",
} as const;
const id = /^[A-Za-z0-9][A-Za-z0-9_.:-]{0,159}$/u;
const handle = /^[A-Za-z0-9][A-Za-z0-9-]{0,38}$/u;
const cursor = /^[A-Za-z0-9_-]{1,1024}$/u;
const kind = (value: unknown, pattern: RegExp): value is string => typeof value === "string" && pattern.test(value);
export function parseSelector(input: URLSearchParams): Selector | null {
  const allowed = ["view", "id", "q", "status", "cursor", "limit"];
  if (Array.from(input.keys()).some(key => !allowed.includes(key) || input.getAll(key).length !== 1)) return null;
  const view = input.get("view") ?? "list";
  if (view !== "list" && view !== "work" && view !== "contributor" && view !== "target") return null;
  const selected = input.get("id");
  if (view === "list" ? selected !== null : !kind(selected, view === "contributor" ? handle : id)) return null;
  const q = input.get("q")?.trim();
  const status = input.get("status");
  const key = input.get("cursor");
  const limit = input.get("limit") ?? (view === "work" ? "1" : "12");
  if ((input.has("q") && (view !== "list" || (q?.length ?? 0) > 96)) ||
      (status !== null && (view !== "list" || !Object.hasOwn(statusLabels, status))) ||
      (key !== null && (view === "work" || !cursor.test(key))) ||
      !/^(?:[1-9]|1\d|20)$/u.test(limit) || (view === "work" && limit !== "1")) return null;
  return { view, limit: Number(limit), ...(selected && { id: selected }), ...(q && { q }),
    ...(status && { status: status as Status }), ...(key && { cursor: key }) };
}
