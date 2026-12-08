// Qualification-only helper: never read hidden server-rendered valuation text.
import assert from 'node:assert/strict';

export const detailSelector = '#rule-explanation';
export const catalogueSelector = 'ul a[href^="/contributions/"]';

export async function visiblePublicationState(page, selector, timeout = 10000) {
  // CurrentCut deliberately renders a hidden subtree until its exact-cut
  // confirmation finishes. Wait for a terminal visible state, not just load.
  const handle = await page.waitForFunction(({ selector }) => {
    const main = document.querySelector('main');
    if (!main) return false;
    const visible = el => el.getClientRects().length > 0 &&
      getComputedStyle(el).visibility === 'visible' && !el.closest('[hidden]');
    const statuses = [...main.querySelectorAll('[role="status"]')]
      .filter(visible).map(el => el.innerText);
    if (statuses.some(s => s.includes('These records have changed'))) return 'stale';
    if (statuses.some(s => s.includes('Contribution records are temporarily unavailable.'))) return 'unavailable';
    if ([...main.querySelectorAll(selector)].some(visible) &&
        !statuses.some(s => s.includes('Checking publication'))) return 'ready';
    return false;
  }, { selector }, { timeout });
  try { return await handle.jsonValue(); } finally { await handle.dispose(); }
}

async function cutAt(page, origin) {
  const response = await page.request.get(origin + '/api/recognition?check=1&view=list&limit=1');
  if (response.status() !== 200) return null;
  const { cut } = await response.json();
  assert.ok(cut && Number.isSafeInteger(cut.epoch) && Number.isSafeInteger(cut.generation) &&
    /^[a-f0-9]{64}$/.test(cut.digest) && Number.isFinite(Date.parse(cut.expiresAt)), 'Malformed cut confirmation');
  return JSON.stringify([cut.epoch, cut.generation, cut.digest, cut.expiresAt]);
}

export async function confirmedNavigation(page, origin, path, selector, { allowStale = false } = {}) {
  // Two attempts only, and only if a valid public cut really changed during
  // the failed navigation. A missing record, stalled hydration or same-cut
  // failure still fails qualification. No bypass of CurrentCut or its expiry.
  for (let attempt = 0; attempt < 2; attempt++) {
    const before = await cutAt(page, origin);
    const response = await page.goto(origin + path);
    assert.equal(response?.status(), 200, path);
    let state;
    try { state = await visiblePublicationState(page, selector); }
    catch (error) {
      throw new Error(`No terminal visible publication state at ${path}: ${(await page.locator('main').innerText().catch(() => '')).slice(0, 500)}`, { cause: error });
    }
    if (state === 'ready') return state;
    if (state === 'stale' && allowStale) return state;
    const after = await cutAt(page, origin);
    if (attempt === 0 && state === 'unavailable' && before && after && before !== after) {
      console.log(`Observed publication cut rollover during ${path}; one fresh navigation`);
      continue;
    }
    assert.fail(`${path}: expected visible confirmed publication, got ${state}`);
  }
  assert.fail(`${path}: confirmed navigation exhausted`);
}
