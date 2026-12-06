import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import test from "node:test";

const local = key => {
  if (!process.env[key]) return null;
  const url = new URL(process.env[key]);
  assert.match(url.origin, /^http:\/\/127\.0\.0\.1:[1-9][0-9]{3,4}$/u);
  return url.origin;
};
const enabled = local("LTS_NATIVE_RECOGNITION_URL");
const disabled = local("LTS_NATIVE_DISABLED_URL");
const unavailable = local("LTS_NATIVE_UNAVAILABLE_URL");
const workId = process.env.LTS_NATIVE_RECOGNITION_WORK;
const pendingId = process.env.LTS_NATIVE_PENDING_WORK;
const heldId = process.env.LTS_NATIVE_HELD_WORK;
const profile = process.env.LTS_NATIVE_PROFILE_HANDLE ?? "fixture-verifier";
const target = process.env.LTS_NATIVE_TARGET_ID ?? "fixture-interval-cover";
const hypothesis = process.env.LTS_NATIVE_HYPOTHESIS_ID;
const withdrawalPid = process.env.LTS_NATIVE_WITHDRAWAL_PID;
const readerPort = process.env.LTS_NATIVE_WITHDRAWAL_READER_PORT;
const pathFor = id => `/contributions/${encodeURIComponent(id)}`;

test("the disabled application keeps legacy routes available and withholds recognition", { skip: !disabled }, async () => {
  for (const route of ["/", "/contributors", "/a/fixture-verifier", "/p/cert-fixture-proof"]) {
    const response = await fetch(disabled + route);
    assert.equal(response.status, 200, route);
    const html = await response.text();
    assert.doesNotMatch(html, /\/contributions\/guide|id="contributions"/u, route);
  }
  for (const route of ["/contributions", "/contributions/guide", "/api/recognition?view=contributor&id=fixture-verifier&limit=4"]) {
    assert.equal((await fetch(disabled + route)).status, 404, route);
  }
});

test("unavailable or withdrawn publication leaves the native legacy application intact", { skip: !unavailable }, async () => {
  assert.equal((await fetch(unavailable + "/a/fixture-verifier")).status, 200);
  assert.equal((await fetch(unavailable + "/p/cert-fixture-proof")).status, 200);
  const overlay = await fetch(unavailable + "/api/recognition?view=contributor&id=fixture-verifier&limit=4");
  assert.equal(overlay.status, 503);
  assert.match(overlay.headers.get("Cache-Control"), /private, no-store/u);
  const records = await fetch(unavailable + "/contributions");
  assert.equal(records.status, 200);
  assert.match(await records.text(), /Contribution records are temporarily unavailable/u);
});

test("server-rendered recognition uses the reconciled service and the guide preserves existing routes", { skip: !enabled || !workId }, async t => {
  const { chromium, webkit } = await import(process.env.PLAYWRIGHT_MODULE ?? "playwright");
  for (const engine of [chromium, webkit]) {
    await t.test(engine.name(), async t => {
      const browser = await engine.launch();
      t.after(() => browser.close());
      const page = await browser.newPage({ viewport: { width: 320, height: 900 } });
      page.setDefaultTimeout(7500);
      await page.route("**/*", route => new URL(route.request().url()).origin === enabled ? route.continue() : route.abort());
      await page.goto(enabled + "/contributions/guide");
      await page.getByRole("heading", { name: "Points Guide", exact: false }).waitFor();
      const guide = await page.locator("main").textContent();
      assert.match(guide, /52 work types/u);
      assert.match(guide, /registered-blocker rule \(C07\)/u);
      assert.match(guide, /0\.50.*3\.00.*10\.00.*20\.00.*No fixed ceiling/su);
      assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true);
      await page.goto(enabled + pathFor(workId));
      await page.getByRole("heading", { name: "How the rule reached this result" }).waitFor();
      const work = await page.locator("main").innerText();
      assert.match(work, /Hypothetical valuation.*Contribution Points/su);
      assert.match(work, /Synthetic evidence/u);
      assert.match(work, /Earned Contribution Points.*No award was issued/su);
      assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true);
      if (pendingId) {
        await page.goto(enabled + pathFor(pendingId));
        await page.getByText("No current valuation.", { exact: true }).waitFor();
        assert.match(await page.locator("main").innerText(), /Pending review.*No current valuation/su);
      }
      if (heldId) {
        await page.goto(enabled + pathFor(heldId));
        await page.getByRole("heading", { name: "How the rule reached this result" }).waitFor();
        const held = await page.locator("main").innerText();
        assert.match(held, /Accounting held.*Hypothetical valuation.*3\.00 Contribution Points/su);
        assert.match(held, /Earned Contribution Points.*No award was issued/su);
      }
      const placements = [[`/a/${encodeURIComponent(profile)}`, "view=contributor"], [`/p/${encodeURIComponent(target)}`, "view=target"]];
      if (hypothesis) placements.push([`/p/${encodeURIComponent(hypothesis)}`, "view=target"]);
      for (const [pagePath, selector] of placements) {
        const request = page.waitForResponse(response => response.url().includes(`/api/recognition?${selector}`));
        await page.goto(enabled + pagePath);
        const response = await request;
        assert.equal(response.status(), 200);
        assert.match(response.headers()["cache-control"], /private, no-store/u);
        assert.equal(response.request().headers().authorization, undefined);
        const snapshot = await response.json();
        assert.ok(snapshot.records.length > 0, pagePath);
        await page.locator("#contributions").waitFor();
      }
    });
  }
});

test("withdrawn records stay hidden on restoration and ordinary browser history", {
  skip: !enabled || !workId || !withdrawalPid || !readerPort,
}, async t => {
  assert.match(withdrawalPid, /^[1-9][0-9]+$/u);
  assert.match(readerPort, /^[1-9][0-9]{3,4}$/u);
  const command = execFileSync("ps", ["-p", withdrawalPid, "-o", "command="], { encoding: "utf8" });
  assert.ok(command.includes("/lts-integrated-review.") && command.includes("/scripts/recognition-integration/review_service.py") &&
    command.includes(`--port ${readerPort} `), "Withdrawal must use a disposable publisher on the specified reader port");
  const { chromium, webkit } = await import(process.env.PLAYWRIGHT_MODULE ?? "playwright");
  const path = pathFor(workId);
  const pages = [];
  for (const engine of [chromium, webkit]) {
    const browser = await engine.launch(engine.name() === "chromium" ? { ignoreDefaultArgs: ["--disable-back-forward-cache"] } : {});
    t.after(() => browser.close());
    const page = await browser.newPage();
    const restored = await browser.newPage();
    const legacy = await browser.newPage();
    for (const inTest of [page, restored, legacy]) {
      inTest.setDefaultTimeout(7500);
      await inTest.route("**/*", route => new URL(route.request().url()).origin === enabled ||
        route.request().url().startsWith("data:") ? route.continue() : route.abort());
    }
    await page.goto(enabled + "/contributions");
    const destination = page.locator(`main a[href="${path}"]`);
    await destination.waitFor();
    const request = page.waitForRequest(request => new URL(request.url()).pathname === path);
    await destination.click();
    const arrival = await request;
    assert.equal(arrival.resourceType(), "document", engine.name());
    assert.equal(arrival.headers().rsc, undefined, engine.name());
    await page.getByRole("heading", { name: "How the rule reached this result" }).waitFor();
    await restored.goto(enabled + path);
    await restored.getByRole("heading", { name: "How the rule reached this result" }).waitFor();
    await legacy.goto(`${enabled}/a/${encodeURIComponent(profile)}`);
    await legacy.locator("#contributions").waitFor();
    await legacy.goto(enabled + "/contributors");
    pages.push({ page, restored, legacy });
  }

  process.kill(Number(withdrawalPid), "SIGUSR1");
  await expectWithdrawal();
  for (const { page, restored, legacy } of pages) {
    // Exercise the BFCache lifecycle even if this browser declines a real restoration.
    const hidden = await restored.evaluate(() => {
      const marker = document.getElementById("rule-explanation");
      window.dispatchEvent(new PageTransitionEvent("pagehide", { persisted: true }));
      const hidden = Boolean(marker?.closest("[hidden]"));
      window.dispatchEvent(new PageTransitionEvent("pageshow", { persisted: true }));
      return hidden;
    });
    assert.equal(hidden, true, "The previously rendered valuation must be synchronously hidden before restoration");
    await restored.getByText("Contribution records are temporarily unavailable.").waitFor();
    await page.goBack();
    await page.getByText("Contribution records are temporarily unavailable.").waitFor();
    assert.equal(await page.locator(`main a[href="${path}"]`).isVisible(), false);
    await page.goForward();
    await page.getByText("Contribution records are temporarily unavailable.").waitFor();
    assert.equal(await page.getByRole("heading", { name: "How the rule reached this result" }).isVisible(), false);
    const freshScope = legacy.waitForResponse(response => response.url().includes("/api/recognition?view=contributor"));
    await legacy.goBack();
    assert.equal((await freshScope).status(), 503);
    assert.equal(await legacy.locator("#contributions").isVisible(), false);
    await legacy.getByRole("heading", { level: 1, name: `@${profile}` }).waitFor();
  }

  async function expectWithdrawal() {
    const deadline = Date.now() + 5000;
    while (Date.now() < deadline) {
      const response = await fetch(`${enabled}/api/recognition?check=1&view=work&limit=1&id=${encodeURIComponent(workId)}`);
      if (response.status === 503) return;
      await new Promise(resolve => setTimeout(resolve, 100));
    }
    assert.fail("The isolated publisher did not withhold the withdrawn cut");
  }
});

test("the native mixed cut displays the reconciled mathematical routes and only hypothetical points",
  { skip: !enabled }, async t => {
    const { chromium, webkit } = await import(process.env.PLAYWRIGHT_MODULE ?? "playwright");
    for (const engine of [chromium, webkit]) {
      await t.test(engine.name(), async t => {
        const browser = await engine.launch();
        t.after(() => browser.close());
        const page = await browser.newPage({ viewport: { width: 320, height: 900 } });
        page.setDefaultTimeout(7500);
        await page.route("**/*", route => new URL(route.request().url()).origin === enabled ? route.continue() : route.abort());
        await page.goto(enabled + "/contributions");
        const links = page.locator('main a[href^="/contributions/mathematical%3A"]');
        await links.first().waitFor();
        const paths = await links.evaluateAll(nodes => nodes.map(node => node.getAttribute("href")));
        assert.ok(paths.length >= 5);
        assert.equal(new Set(paths).size, paths.length);
        const titles = [];
        let exceptional = false;
        for (const path of paths) {
          const response = await page.goto(enabled + path);
          assert.equal(response.status(), 200, path);
          await page.getByRole("heading", { name: "How the rule reached this result" }).waitFor();
          titles.push(await page.getByRole("heading", { level: 1 }).innerText());
          const body = await page.locator("main").innerText();
          assert.match(body, /Synthetic evidence/u);
          assert.match(body, /Hypothetical valuation\s+[\d,.]+ Contribution Points/u);
          assert.match(body, /Earned Contribution Points\s+None\. No award was issued\./u);
          assert.match(body, /mathematical-verified-units-v1/u);
          exceptional ||= /27\.30 Contribution Points · Exceptional/u.test(body);
          assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true, path);
        }
        for (const route of [/complete proof/iu, /disproof/iu, /partial result/iu, /reusable lemma/iu, /research transfer/iu])
          assert.ok(titles.some(title => route.test(title)), titles.join(", "));
        assert.ok(exceptional, "The reconciled synthetic Exceptional result must be visible");
        const placements = [
          ["target", target],
          ["contributor", profile],
          ...(hypothesis ? [["target", hypothesis]] : []),
        ];
        for (const [view, id] of placements) {
          const query = new URLSearchParams({ view, id, limit: "4" });
          const response = await page.request.get(`${enabled}/api/recognition?${query}`);
          assert.equal(response.status(), 200, `${view} ${id}`);
          const snapshot = await response.json();
          assert.equal(snapshot.schema, "lts.recognition.public.v2");
          assert.ok(snapshot.mathematicalPolicies.length > 0);
          assert.ok(snapshot.records.some(record => record.valuation?.ruleId === "mathematical-verified-units-v1"));
          assert.ok(snapshot.records.every(record => record.earned === false));
        }
      });
    }
  });
