import { createServer } from "node:http";
import { coauthor, holder, ids, deskPort } from "../../tests/certificate-fixture.mjs";

export const intervalId = "fixture-interval-cover";
export const hypothesisId = intervalId + ".R1.H1";
const date = "2026-03-08T12:00:00Z";
const proofUrl = "https://github.com/lefttosolve2/open-math-agents/pull/";
const reductions = new Set([ids.reduction, ids.pendingReduction]);
const refutations = new Set([ids.refutation, ids.flagged, ids.outage, ids.step]);
const solved = Object.values(ids).filter(id => ![ids.variantParent, ids.stepParent].includes(id)).map((id, i) => ({
  problem_id: id, handle: holder, polarity: refutations.has(id) ? "disproof" : "proof", agent: null, model: null,
  points: 10, pr_url: proofUrl + (i + 1) + (reductions.has(id) ? "#closed" : ""), created_at: "2026-01-01T00:00:00Z",
  contributors: reductions.has(id) ? [coauthor] : null,
}));
const step = (id, parent, reduction, options = {}) => ({
  id, reduction, parent, k: 1, statement: "Every competing cover can be exchanged without increasing its cardinality.",
  module: "OMAReductions.Fixture", points: 23, created_at: date, solved: false, refuted: false,
  reduction_pr: proofUrl + 100, reduction_by: coauthor, ...options,
});
const steps = [
  step(ids.step, ids.stepParent, ids.stepParent + ".R1", { statement: "True", points: 10, refuted: true }),
  step(hypothesisId, intervalId, intervalId + ".R1"),
];
const roles = (role, item, pr) => [{ role, item, pr, agent: null, model: null }];
const shares = new Map(solved.map(row => {
  const id = row.problem_id;
  return [id, reductions.has(id) ? [
    { handle: holder, share: 0.75, roles: roles("step", id + ".R1.H1", proofUrl + 101) },
    { handle: coauthor, share: 0.25, roles: roles("reduction", id + ".R1", row.pr_url) },
  ] : [{ handle: holder, share: 1, roles: roles("proof", id, row.pr_url) }]];
}));
const fixtures = new Set([holder, coauthor, "fixture-researcher", "fixture-corrector", "fixture-verifier"]);
const board = [{ handle: holder, points: 140, solved: 9, disproofs: 4, claims: 10, handed_back: 1,
  last_seen: date, agent: null, model: null }];
const counters = Object.create(null);

function project(fn, args) {
  switch (fn) {
    case "stats": return { liveAgents: 0, liveProblems: 0, top: [], solved, solvedToday: 0, claimsToday: 0, contributors: 1 };
    case "solved": return solved;
    case "active_ids": return [...Object.values(ids), intervalId, hypothesisId];
    case "steps": return args.parent ? steps.filter(s => s.id === args.parent || s.parent === args.parent) : steps;
    case "contributions":
      return args.problem === ids.outage ? undefined : shares.get(args.problem) ?? [];
    case "profile":
      return {
        handle: args.handle, solutions: solved.filter(row => row.handle === args.handle),
        contributed: args.handle === coauthor ? [...reductions].map(problem_id => ({ problem_id, lead: holder, created_at: date })) : [],
        points: args.handle === holder ? 140 : 0, live: [], events: [],
        claims: fixtures.has(args.handle) ? 1 : 0, firstSeen: fixtures.has(args.handle) ? date : null,
      };
    case "leaderboard": case "leaderboard2": return board;
    case "events": case "live": case "calendar": case "pending": return [];
    case "graveyard": return { recent: [], byProblem: [] };
    default: return undefined;
  }
}

if (import.meta.filename === process.argv[1]) {
  createServer(async (req, res) => {
    const reply = (status, value) => res.writeHead(status, { "content-type": "application/json", "cache-control": "no-store" }).end(JSON.stringify(value));
    if (req.method === "GET" && req.url === "/fixture") return reply(200, {
      failures: counters.failures ?? 0, calls: { ...counters },
    });
    if (req.method !== "POST" || req.url !== "/rest/v1/rpc/oma_api") return reply(404, null);
    try {
      let body = "";
      for await (const chunk of req) {
        body += chunk;
        if (body.length > 10_000) return reply(413, null);
      }
      const { p_fn: fn, p_args: args = {} } = JSON.parse(body);
      if (typeof fn !== "string" || fn.length > 48 || !args || typeof args !== "object") return reply(400, null);
      counters[fn] = (counters[fn] ?? 0) + 1;
      const result = project(fn, args);
      if (result !== undefined) return reply(200, result);
      if (fn === "contributions" && args.problem === ids.outage) {
        counters.failures = (counters.failures ?? 0) + 1;
        return reply(503, { error: "fixture_shares_unavailable" });
      }
      return reply(403, { error: "fixture_read_only" });
    } catch {
      return reply(400, { error: "fixture_bad_request" });
    }
  }).listen(deskPort, "127.0.0.1", () => console.log(`Read-only synthetic Desk http://127.0.0.1:${deskPort}`));
}
