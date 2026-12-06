import policy from "./candidate-v1.2.json" with { type: "json" };
import seal from "./candidate-v1.2.seal.json" with { type: "json" };
import reference from "./category-reference.json" with { type: "json" };
import coverage from "./coverage-v1.2.json" with { type: "json" };

export const finalPolicy = { version: policy.revision, digest: seal.policy_binding_digest };
export const finalBands = Object.keys(policy.bands).map(id => ({
  id: id as keyof typeof policy.bands, label: id[0].toUpperCase() + id.slice(1),
}));

const routes = {
  legacy_only: "Existing Solution Points route",
  legacy_or_distinct_supplement: "Existing route or independently justified separate recognition",
  supplemental: "Independent Contribution Points review",
};
const evidence = new Map(coverage.map(row => [row.id, row]));
export const finalCategories = reference.map(group => ({
  id: group.id, title: group.title,
  rows: group.rows.map(({ id }) => {
    const row = evidence.get(id);
    const rule = policy.categories[id as keyof typeof policy.categories];
    if (!row || !rule) throw new Error(`Missing recognition policy reference for ${id}`);
    return { ...row, title: rule.proposal_work_type, routeLabel: routes[rule.route as keyof typeof routes] };
  }),
}));
