import { generateKeyPairSync } from "node:crypto";
import { factDigest, sha256, signedFact } from "../../lib/recognition/automated/evaluate.mjs";
import { mathematicalScopeDigest } from "../../lib/recognition/implementation/mathematical-valuation.mjs";

const kinds = ["mathematical-calibration-approval", "mathematical-effect-frontier", "verified-mathematical-effect",
  "mathematical-open-comparison"];
const routes = {
  proof: ["complete-proof", "proves-exact-claim"],
  disproof: ["complete-proof", "refutes-exact-claim"],
  partial: ["partial-result", "establishes-proper-subscope"],
  lemma: ["reusable-lemma", "discharges-verified-obligations"],
  transfer: ["research-transfer", "independently-discharge-by-verified-transfer"],
};

// Synthetic calibration and evidence only. No instance sets a real mathematical rate.
export function makeQualifiedMathematicalFixture({ exceptionalFrom = 5, exceptionalRateMinor = null,
  revision = "fixture-math-qualified-1", editRegistry, editContract, openOutcome = false } = {}) {
  const keys = kinds.slice(0, openOutcome ? 4 : 3).map(kind => ({ kind, ...generateKeyPairSync("ed25519") }));
  const trust = new Map(keys.map(({ kind, publicKey }, index) => [
    `test:math-${index}`, { kind, publicKey, validFrom: 1, validThrough: 30, revokedAt: null },
  ]));
  const sign = (index, body, keyIndex = index) =>
    signedFact(`test:math-${index}`, kinds[index], body, keys[keyIndex].privateKey);
  const registry = { schema: `lts.mathematical-comparison-registry.${openOutcome ? "v2" : "v1"}`,
    registeredOrdinal: 9, scopes: [] };
  const cases = {};
  for (const [name, [route, relation]] of Object.entries(routes)) {
    const pin = purpose => sha256(`fixture-math:${name}:${purpose}`);
    const units = ["one", "two", "three", "four", "five"].map(pin).sort();
    const before = units.slice(0, 1);
    const after = route === "complete-proof" ? units : units.slice(0, 3);
    const scope = {
      anchorDigest: pin("qualified-effect"), targetId: `fixture:math-${name}`, statementDigest: pin("complete-claim"),
      equivalentStatements: ["equivalent-statement", "alternate-formalization"].map(pin).sort(), route, units, before, after,
      aliases: [
        { digest: pin("baseline-alias"), units: before },
        { digest: pin("redundant-lemma"), units: [units[1]] },
        { digest: pin("preview-bundle"), units: after },
      ],
    };
    cases[name] = { scope, relation, after, artifactDigest: pin("checked-release"), verificationDigest: pin("retained-verdict"),
      transferSourceDigest: route === "research-transfer" ? pin("original-research") : null };
    if (openOutcome) delete scope.after;
    registry.scopes.push(scope);
  }
  editRegistry?.(registry);
  const comparisonRegistryBytes = Buffer.from(JSON.stringify(registry));
  const thresholds = [{ minimum: 1, band: "limited" }, { minimum: 2, band: "substantive" },
    { minimum: 3, band: "material" }, { minimum: 4, band: "major" }].filter(row => row.minimum < exceptionalFrom);
  const contract = {
    schema: `lts.mathematical-valuation.${openOutcome ? "v3" : "v2"}`,
    revision, domainDigest: sha256(comparisonRegistryBytes),
    rules: [...new Set(Object.values(routes).map(([route]) => route))].map(route => ({
      route, thresholds, exceptionalFrom, exceptionalRateMinor,
    })),
    developmentDigest: sha256("qualified development"), calibrationDigest: sha256("qualified separate calibration"),
    holdoutDigest: sha256("qualified sealed holdout"), adversarialDigest: sha256("qualified adversarial controls"),
  };
  editContract?.(contract);
  const contractBytes = Buffer.from(JSON.stringify(contract));
  const policyDigest = sha256(contractBytes);
  const calibrationApproval = sign(0, { contractDigest: policyDigest, authorizationDigest: sha256("qualified fixture authority"),
    validationDigest: sha256("qualified independent fixture verification"), activationOrdinal: 12 });
  const config = { contractBytes, policyDigest, comparisonRegistryBytes, calibrationApproval, trust, asOf: 15 };

  function packet(name, { frontier: extra = {}, outcome: more = {}, comparison: witness = {} } = {}) {
    const { scope, relation, after, artifactDigest, verificationDigest, transferSourceDigest } = cases[name];
    const scopeDigest = mathematicalScopeDigest(scope.anchorDigest);
    const frontier = sign(1, { contractDigest: policyDigest, effectScopeDigest: scopeDigest, statementDigest: scope.statementDigest,
      route: scope.route, ordinal: registry.registeredOrdinal, units: scope.units, before: scope.before, ...extra });
    const statementDigest = scope.route === "partial-result" ? scope.equivalentStatements[0] : scope.statementDigest;
    const outcome = sign(2, { frontierDigest: factDigest(frontier), scopeDigest, route: scope.route, relation, ordinal: 13,
      statementDigest, artifactDigest, verificationDigest, transferSourceDigest,
      after: openOutcome ? after : scope.after, ...more });
    if (!openOutcome) return { frontier, outcome };
    const comparison = sign(3, { outcomeDigest: factDigest(outcome), scopeDigest,
      achievementDigest: sha256(`fixture open mathematical achievement:${name}`),
      after: [...(more.after ?? after)].sort(), ...witness });
    return { frontier, outcome, comparison };
  }
  return { cases, config, packet, sign };
}
