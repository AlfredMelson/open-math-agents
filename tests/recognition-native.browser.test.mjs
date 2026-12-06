import assert from "node:assert/strict";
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
const profile = process.env.LTS_NATIVE_PROFILE_HANDLE ?? "fixture-verifier";
const target = process.env.LTS_NATIVE_TARGET_ID ?? "cert-fixture-proof";
const hypothesis = process.env.LTS_NATIVE_HYPOTHESIS_ID;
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
        assert.match(await page.locator("main").innerText(), /Pending review.*No current valuation/su);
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
