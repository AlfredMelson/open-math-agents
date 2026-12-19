// Retain the public GitHub receipts repository-evidence reads for one PR: read-only GETs, written as pinned
// projections ({request, http, data}) plus an inventory of their SHA-256 digests. It grants and changes nothing.
// Usage: node scripts/recognition-automated/retain-pr-evidence.mjs <pr-number> <output-directory>
// Set GITHUB_TOKEN to raise the rate limit; the token is only sent to api.github.com.
import { createHash } from "node:crypto";
import { mkdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

const REPO = "lefttosolve2/open-math-agents";
const API = "https://api.github.com/";
const MAX_PAGES = 100;

async function get(path) {
  const headers = { Accept: "application/vnd.github+json", "User-Agent": "lts-readonly-evidence", "X-GitHub-Api-Version": "2022-11-28" };
  if (process.env.GITHUB_TOKEN) headers.Authorization = "Bearer " + process.env.GITHUB_TOKEN;
  const reply = await fetch(new URL(path, API), { headers });
  if (reply.status !== 200) throw new Error(`GET ${path} returned ${reply.status}`);
  const next = /<([^>]+)>;\s*rel="next"/.exec(reply.headers.get("link") ?? "")?.[1] ?? null;
  return { data: await reply.json(), next: next && new URL(next).origin + "/" === API ? next.slice(API.length) : null };
}

// Every page, in order. `complete` is the attestation the adapter needs before trusting a listing's earliest entry.
export async function allPages(path, fetchPage = get) {
  const data = [];
  for (let page = 0, next = path; next; page++) {
    if (page === MAX_PAGES) return { data, complete: false };
    const reply = await fetchPage(next);
    if (!Array.isArray(reply.data)) throw new Error(`GET ${next} did not return a list`);
    data.push(...reply.data);
    next = reply.next;
  }
  return { data, complete: true };
}

const account = user => user && { id: user.id, login: user.login, type: user.type };
export const projectRepository = r => ({ id: r.id, full_name: r.full_name, default_branch: r.default_branch });
export const projectPull = p => ({ number: p.number, head_sha: p.head.sha, merge_commit_sha: p.merge_commit_sha,
  actor: account(p.user), merged: p.merged, state: p.state, merged_at: p.merged_at, created_at: p.created_at,
  head_ref: p.head.ref, head_repo: p.head.repo?.full_name ?? null });
export const projectCommit = c => ({ sha: c.sha, author: account(c.author), signature_verified: c.commit?.verification?.verified === true });
// Keep only server-clock review facts; contributor-set commit dates are deliberately dropped.
export const projectTimeline = events => events.map(e => e.event === "reviewed"
  ? { event: e.event, commit_id: e.commit_id ?? null, submitted_at: e.submitted_at ?? null } : { event: e.event });
export const projectActivity = entries => entries.map(a => ({ activity_type: a.activity_type, before: a.before, after: a.after, timestamp: a.timestamp }));

export async function retainPullRequestEvidence(number, fetchPage = get) {
  if (!Number.isSafeInteger(number) || number < 1) throw new TypeError("A positive PR number is required");
  const base = "repos/" + REPO;
  const one = async (request, project) => ({ request, http: 200, data: project((await fetchPage(request)).data) });
  const repository = await one(base, projectRepository);
  const pullRequest = await one(`${base}/pulls/${number}`, projectPull);
  const pr = pullRequest.data;
  const headCommit = await one(`${base}/commits/${pr.head_sha}`, projectCommit);
  const timelineRequest = `${base}/issues/${number}/timeline?per_page=100`;
  const timeline = await allPages(timelineRequest, fetchPage);
  const receipts = { repository, pullRequest, headCommit,
    timeline: { request: timelineRequest, http: 200, data: projectTimeline(timeline.data), complete: timeline.complete } };
  if (pr.head_repo && pr.head_ref) {
    const request = `repos/${pr.head_repo}/activity?ref=${encodeURIComponent("refs/heads/" + pr.head_ref)}&direction=asc&per_page=100`;
    try {
      const activity = await allPages(request, fetchPage);
      receipts.activity = { request, http: 200, data: projectActivity(activity.data), complete: activity.complete };
    } catch { /* A deleted head branch or fork has no activity; the adapter then falls back to PR creation. */ }
  }
  return receipts;
}

async function main([number, destination]) {
  const receipts = await retainPullRequestEvidence(Number(number));
  mkdirSync(destination, { recursive: true });
  const inventory = {};
  for (const [name, receipt] of Object.entries(receipts)) {
    const bytes = Buffer.from(JSON.stringify(receipt));
    writeFileSync(join(destination, name + ".json"), bytes);
    inventory[name + ".json"] = createHash("sha256").update(bytes).digest("hex");
  }
  writeFileSync(join(destination, "inventory.json"), JSON.stringify(inventory, null, 2) + "\n");
  console.log(JSON.stringify(inventory, null, 2));
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  main(process.argv.slice(2)).catch(error => { console.error(error.message); process.exitCode = 1; });
}
