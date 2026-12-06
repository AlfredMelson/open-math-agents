import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import test from "node:test";

const root = new URL("../", import.meta.url);
const read = path => readFileSync(new URL(path, root));
const json = path => JSON.parse(read(path));
const digest = bytes => createHash("sha256").update(bytes).digest("hex");
const design = json("docs/contribution-points/unified-routing.json");

test("the 52 future routes preserve all archival category objects and readiness labels", () => {
  const proposal = json(design.sources.sealedProposal.path);
  const earlier = json(design.sources.sealedAutomatedMatrix.path);
  const proposalSeal = json("lib/recognition/policy/candidate-v1.2.seal.json");
  const earlierSeal = json("lib/recognition/automated/policy.seal.json");
  const expectedSources = [
    [design.sources.sealedProposal, proposalSeal.artifact_sha256],
    [design.sources.sealedAutomatedMatrix, earlierSeal.categoryMatrixSha256],
  ];
  for (const [source, expected] of expectedSources) {
    assert.equal(digest(read(source.path)), expected);
    assert.equal(source.sha256, expected);
  }
  assert.equal(design.sources.sealedProposal.revision, proposal.revision);
  assert.equal(design.categories.length, 52);
  assert.deepEqual(design.categories.map(row => row.id), Object.keys(proposal.categories));
  const archived = new Map(earlier.rows.map(row => [row.id, row]));
  const routes = new Map();
  for (const row of design.categories) {
    const sealed = proposal.categories[row.id];
    assert.deepEqual(row.sealedProposal, sealed);
    assert.equal(row.sealedAutomatedStatus, archived.get(row.id).status);
    assert.equal(sealed.route, archived.get(row.id).route);
    assert.equal(sealed.proposal_work_type, archived.get(row.id).name);
    routes.set(sealed.route, 1 + (routes.get(sealed.route) ?? 0));
    assert.deepEqual(Object.keys(row.future).sort(),
      ["evidenceFamily", "requiredFactIds", "valuationRequirement", "valuationRuleState"]);
    assert.equal(row.future.valuationRuleState, "pending");
    assert.ok(row.future.requiredFactIds.length >= 3);
    assert.equal(new Set(row.future.requiredFactIds).size, row.future.requiredFactIds.length);
    assert.ok(row.future.valuationRequirement.length >= 70);
  }
  assert.deepEqual(Object.fromEntries(routes), { legacy_only: 2, legacy_or_distinct_supplement: 6, supplemental: 44 });
});

test("the future schedule, entitlement key and valuation gates remain review-only", () => {
  assert.equal(design.designStatus, "review_only");
  assert.equal(design.legacyRouteInterpretation, "transitional_compatibility");
  const route = design.unifiedRoute;
  assert.equal(route.intendedForAllListedTypes, true);
  assert.equal(route.valuationRuleState, "pending");
  assert.equal(route.activationAllowed, false);
  assert.deepEqual(route.originalPoolKey, ["accountingNamespace", "canonicalEffectId"]);
  assert.deepEqual(route.bandMinorUnits, { limited: 50, substantive: 300, material: 1000, major: 2000, exceptional: null });
  assert.equal(route.exceptionalFixedPolicyMaximumMinorUnits, null);
  assert.equal(route.exceptionalValuationRuleState, "pending");
  const facts = id => design.categories.find(row => row.id === id).future.requiredFactIds;
  assert.ok(facts("A01").includes("exact_claim_and_polarity"));
  assert.ok(facts("A01").includes("earlier_effect_and_entitlement_map"));
  assert.ok(facts("A02").includes("original_mathematical_authorship"));
  assert.ok(facts("A02").includes("first_or_additional_usable_formal_capability"));
});
