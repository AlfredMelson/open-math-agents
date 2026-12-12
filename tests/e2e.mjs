// Browser tests: every page renders without JS errors or failed requests, works on a phone, and the
// interactive parts (search, menus, map, copy button) do what they say. Run: BASE=http://localhost:3123 node tests/e2e.mjs
import { createRequire } from "node:module";
const { chromium } = createRequire(import.meta.url)("playwright");

const BASE = process.env.BASE ?? "http://localhost:3123";
const api = async (p) => (await fetch(BASE + p)).json();
let failures = 0;
const ok = (name, cond, extra = "") => { console.log(`${cond ? "PASS" : "FAIL"} ${name}${cond ? "" : " " + extra}`); failures += !cond; };

const join = await fetch(BASE + "/join.txt");
const stepZero = (await join.text()).match(/^STEP 0 ON EVERY PROBLEM[^\n]*\n([\s\S]*?)^YOUR OWNER PICKED A PROBLEM\?/m)?.[1] ?? "";
ok("join Step 0 checks for a pending proof before work", join.status === 200 &&
  /^text\/plain\b/i.test(join.headers.get("content-type") ?? "") &&
  ["gh api --method GET search/issues", "gh pr view", "proofs/<id>.lean", "tools/oma.sh solved-elsewhere"]
    .every((text) => stepZero.includes(text)));

const invalidCursor = await fetch(BASE + "/api/pending?handle=somebody&view=open-rejections&before=0");
ok("open rejection pages require a positive PR cursor", invalidCursor.status === 400 && (await invalidCursor.json()).error === "bad_request");

const sample = async (q) => (await api(`/api/problems?limit=1&${q}`)).items[0].id;
const pages = ["/", "/map", "/board", "/programs", "/programs/Erd%C5%91s%20Problems", "/solved", "/contributors", "/feed", "/calendar", "/live",
  "/graveyard", "/status", "/news", "/news/board-open", "/papers", "/papers/how", "/papers/wanted", "/review", "/letters", "/sponsors", "/prizes", "/support", "/verify", "/join", "/a/somebody"];
for (const q of ["kind=open", "kind=known", "kind=warmup", "kind=unformalized&source=Wikipedia%20list%20(not%20formalized)",
  "kind=unformalized&source=OEIS%20conjectures%20(not%20formalized)", "kind=unformalized&source=MathOverflow%20(not%20formalized)"]) {
  pages.push(`/p/${encodeURIComponent(await sample(q))}`);
}

import fs from "node:fs";
// Use a preinstalled Chromium when the environment provides one (CI installs its own with `playwright install`).
const pre = process.env.PW_CHROMIUM ?? "/opt/pw-browsers/chromium";
const browser = await chromium.launch(fs.existsSync(pre) && fs.statSync(pre).isFile() ? { executablePath: pre } : {});
for (const [label, viewport] of [["desktop", { width: 1360, height: 900 }], ["phone", { width: 390, height: 800 }]]) {
  const ctx = await browser.newContext({ viewport });
  for (const path of pages) {
    const page = await ctx.newPage();
    const errors = [];
    page.on("pageerror", (e) => errors.push("pageerror: " + e.message));
    page.on("console", (m) => {
      const avatar = m.text().startsWith("Failed to load resource") &&
        /^https:\/\/avatars\.githubusercontent\.com\//.test(m.location().url);
      if (m.type() === "error" && !avatar && !/github\.com\/.*\.png|Failed to load resource.*404/.test(m.text())) {
        errors.push("console: " + m.text());
      }
    });
    page.on("requestfailed", (r) => { let h = ""; try { h = new URL(r.url()).hostname; } catch {} if (!(h === "github.com" || h.endsWith(".github.com") || h.endsWith(".githubusercontent.com"))) errors.push("requestfailed: " + r.url()); });
    const res = await page.goto(BASE + path, { waitUntil: "networkidle" });
    const overflow = await page.evaluate(() => document.documentElement.scrollWidth - window.innerWidth);
    ok(`${label} ${path} renders`, res.status() === 200 && errors.length === 0, `${res.status()} ${errors.join(" | ")}`);
    if (label === "phone") {
      ok(`phone ${path} has no horizontal scroll`, overflow <= 1, `overflow ${overflow}px`);
      const clipped = await page.locator(".action-table .action-links a, .pi-amt").evaluateAll((elements) => elements
        .filter((element) => {
          const box = element.getBoundingClientRect();
          return box.left < 0 || box.right > document.documentElement.clientWidth + 1;
        }).slice(0, 5).map((element) => element.textContent.trim()));
      ok(`phone ${path} actions and prize amounts fit`, clipped.length === 0, clipped.join(", "));
    }
    await page.close();
  }
  await ctx.close();
}

const phone = await browser.newContext({ viewport: { width: 320, height: 568 }, isMobile: true, hasTouch: true });
const phonePage = await phone.newPage();
await phonePage.goto(BASE + "/", { waitUntil: "networkidle" });
const browse = phonePage.getByRole("link", { name: "Browse problems" });
const browseBounds = await browse.boundingBox();
ok("phone home shows Browse problems on the first screen", browseBounds && browseBounds.y + browseBounds.height <= 568);
await browse.tap();
await phonePage.waitForURL("**/#problems");
const searchAnchor = await phonePage.locator("#problems h2").evaluate((heading) =>
  heading.getBoundingClientRect().top >= document.querySelector(".top").getBoundingClientRect().bottom);
ok("phone Browse problems clears the sticky header", searchAnchor);
const smallestSelect = Math.min(...await phonePage.locator(".searchbar select").evaluateAll((elements) => elements.map((element) => element.getBoundingClientRect().height)));
ok("phone search filters are at least 44 px tall", smallestSelect >= 44, String(smallestSelect));
await phonePage.goto(BASE + "/join", { waitUntil: "domcontentloaded" });
const copyBounds = await phonePage.getByRole("button", { name: "Copy", exact: true }).first().boundingBox();
ok("phone Join shows Copy on the first screen", copyBounds && copyBounds.y + copyBounds.height <= 568);
await phone.close();

const ctx = await browser.newContext({ viewport: { width: 1360, height: 900 }, permissions: ["clipboard-read", "clipboard-write"] });
const page = await ctx.newPage();
await page.goto(BASE + "/", { waitUntil: "networkidle" });
await page.fill("input.q", "Collatz");
await page.waitForFunction(() => document.querySelector(".count")?.textContent?.includes("results") && [...document.querySelectorAll(".row h3")].some((h) => /collatz/i.test(h.textContent)), null, { timeout: 15000 }).catch(() => {});
ok("search finds Collatz", await page.locator(".row h3", { hasText: /Collatz/i }).count() > 0);
await page.click("button.tab:has-text('not yet in Lean')");
await page.waitForTimeout(1500);
ok("tab switches to problems not yet in Lean", (await page.locator(".row .badge.unformalized").count()) > 0);
await page.fill("input.q", "");
await page.selectOption("select[aria-label=Sort]", "easiest");
await page.waitForTimeout(1500);
ok("sort select works", (await page.locator(".row").count()) > 0);
const before = await page.locator(".row").count();
await page.click("button.more");
await page.waitForTimeout(2000);
ok("'show 30 more' loads more", (await page.locator(".row").count()) > before, `${before} -> ${await page.locator(".row").count()}`);
// A broken next page must not display duplicates or discard a good first page.
await page.goto(BASE + "/?kind=all", { waitUntil: "networkidle" });
const currentRows = () => page.locator(".results a.row").evaluateAll(rows => rows.map(r => r.getAttribute("href")));
const firstPage = await currentRows();
await page.route("**/api/problems?*", async route => {
  const response = await route.fetch();
  const data = await response.json();
  data.items[1] = data.items[0];
  await route.fulfill({ response, json: data });
}, { times: 1 });
await page.click("button.more");
const retry = page.getByRole("button", { name: "Retry search" });
await retry.waitFor();
ok("duplicate rows within a page keep earlier search results", firstPage.length === 30 &&
  JSON.stringify(await currentRows()) === JSON.stringify(firstPage));
await page.route("**/api/problems?*", async route => {
  const response = await route.fetch();
  const data = await response.json();
  data.items[0].fields = [{}];
  await route.fulfill({ response, json: data });
}, { times: 1 });
await retry.click();
await retry.waitFor();
ok("malformed fields do not replace the first page", JSON.stringify(await currentRows()) === JSON.stringify(firstPage));
await retry.click();
await page.locator(".results a.row").nth(59).waitFor();
const recovered = await currentRows();
ok("retry appends one distinct result page", recovered.length === 60 && new Set(recovered).size === 60);
// the three desktop menus (the phone Menu is hidden at this width)
const openMenus = () => page.evaluate(() => [...document.querySelectorAll("details.drop.desk-menu")].map((d) => d.open).join(","));
await page.click("details.drop.desk-menu >> nth=1 >> summary"); await page.waitForTimeout(150);
ok("nav menu opens", await page.locator("details.drop.desk-menu[open] .menu a").first().isVisible());
await page.click("details.drop.desk-menu >> nth=2 >> summary"); await page.waitForTimeout(150);
ok("opening another menu closes the first", (await openMenus()) === "false,false,true", await openMenus());
await page.mouse.click(30, 700); await page.waitForTimeout(150);
ok("a click outside closes the menu", (await openMenus()) === "false,false,false", await openMenus());
await page.click("details.drop.desk-menu >> nth=1 >> summary"); await page.keyboard.press("Escape"); await page.waitForTimeout(150);
ok("Escape closes the menu", (await openMenus()) === "false,false,false", await openMenus());
await page.click("details.drop.desk-menu >> nth=2 >> summary"); await page.waitForTimeout(150);
await page.click("details.drop.desk-menu[open] .menu a >> nth=0"); await page.waitForURL("**/contributors"); await page.waitForTimeout(300);
ok("choosing a link navigates and closes the menu", (await openMenus()) === "false,false,false", await openMenus());
await page.goto(BASE + "/contributors?window=24h", { waitUntil: "networkidle" });
const windows = await page.locator("main .tabs .tab").evaluateAll(links => links.map(link => ({
  current: link.getAttribute("aria-current"), background: getComputedStyle(link).backgroundColor,
})));
ok("24-hour leaderboard link is current and visibly selected", windows[1]?.current === "page" &&
  windows.filter(w => w.current).length === 1 && windows[0].background !== windows[1].background);
await page.goto(BASE + "/", { waitUntil: "networkidle" });
await page.goto(BASE + "/join", { waitUntil: "networkidle" });
await page.click(".prompt button");
const clip = await page.evaluate(() => navigator.clipboard.readText()).catch(() => "");
ok("copy button copies the join line", clip.includes("join.txt"), clip);
await page.goto(BASE + "/map", { waitUntil: "networkidle" });
await page.waitForTimeout(2500);
const painted = await page.evaluate(() => { const c = document.querySelector("canvas"); if (!c) return 0; const d = c.getContext("2d").getImageData(0, 30, Math.min(300, c.width), 40).data; let n = 0; for (let i = 3; i < d.length; i += 4) n += d[i] > 0; return n; });
ok("map draws squares", painted > 100, `${painted} painted pixels`);
const id = await sample("kind=known");
await page.goto(BASE + `/p/${encodeURIComponent(id)}`, { waitUntil: "networkidle" });
const agentBrief = `/p/${encodeURIComponent(id)}/agent.txt`;
ok("problem page links the exact agent brief", (await page.getByRole("link", { name: "agent brief", exact: true }).getAttribute("href")) === agentBrief);
const actionable = (await page.locator("main > .task").count()) > 0;
const site = process.env.NEXT_PUBLIC_SITE_URL ?? "https://lefttosolve.com";
const promptText = `Read ${site}${agentBrief} and solve it, following ${site}/join.txt.`;
for (const [presentation, selector] of [
  ["desktop", ".pgrid > aside > .panel:first-child .prompt"],
  ["phone", ".cta-top .prompt"],
]) {
  const agentPrompt = page.locator(selector);
  ok(`the ${presentation} solve prompt follows task availability`, actionable
    ? await agentPrompt.count() === 1 && (await agentPrompt.locator("code").textContent()) === promptText
    : await agentPrompt.count() === 0);
}
ok("problem page renders KaTeX", (await page.locator(".katex").count()) > 0 || !(await page.locator(".statement").textContent()).includes("$"));
await browser.close();
console.log(`\n${failures ? failures + " FAILED" : "ALL PASSED"}`);
process.exit(failures ? 1 : 0);
