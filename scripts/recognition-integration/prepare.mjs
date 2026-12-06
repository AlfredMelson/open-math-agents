import { spawnSync } from "node:child_process";
import { mkdirSync, readFileSync, symlinkSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const [site, origin, deskPort, modules, readerPort, tokenPath] = process.argv.slice(2);
if (!site || !modules || !/^http:\/\/127\.0\.0\.1:[1-9][0-9]{3,4}$/.test(origin ?? "")
    || !/^[1-9][0-9]{3,4}$/.test(deskPort ?? "") || (!!readerPort !== !!tokenPath)
    || (readerPort && !/^[1-9][0-9]{3,4}$/.test(readerPort))) throw new Error("Invalid isolated preview binding");
const read = file => readFileSync(join(site, file), "utf8");
const write = (file, value) => writeFileSync(join(site, file), value);
const json = (file, value) => write(file, JSON.stringify(value));
mkdirSync(join(site, "data", "settled_elsewhere"), { recursive: true, mode: 0o700 });
json("data/catalog.json", { problems: [], meta: { upstream: "Isolated fixture catalogue", upstreamCommit: "fixture-interval-cover",
  license: "CC0-1.0", counts: { open: 0, known: 0, warmup: 0 } } });
json("data/elsewhere_cleared.json", { entries: {} });
json("data/settled_elsewhere/community_reports.json", { entries: {} });
json("data/placeholders.json", {});
json("data/utility.json", {});
symlinkSync(modules, join(site, "node_modules"), "dir");
write("tests/certificate-fixture.mjs", read("tests/certificate-fixture.mjs")
  .replace("export const deskPort = 3124;", `export const deskPort = ${deskPort};`));
const fixture = spawnSync(process.execPath, ["tests/certificate-fixture.mjs", "prepare", "initial"], {
  cwd: site, env: { PATH: process.env.PATH }, stdio: "inherit",
});
if (fixture.status !== 0) throw new Error("Could not prepare the existing catalogue fixtures");
const catalogue = JSON.parse(read("data/catalog.json"));
catalogue.problems.push({
  id: "fixture-interval-cover", title: "Minimal interval covers", source: "Erdős Problems", kind: "open",
  fields: ["Combinatorics"], tags: ["intervals"], difficulty: 55, declaration: "IntervalCover.greedy_exchange",
  decl: "IntervalCover.greedy_exchange", lean: "theorem greedy_exchange : True := by\n  trivial", module: "Fixture.IntervalCover",
  file: "Fixture/IntervalCover.lean",
  statement: "Isolated review target. Identify a minimum-cardinality subfamily that covers the interval union.",
});
json("data/catalog.json", catalogue);
write("vite.config.ts", read("vite.config.ts").replace("persistState: false,", "persistState: false, inspectorPort: false,"));

let config = read("cloudflare.config.ts")
  .replace(/NEXT_PUBLIC_SITE_URL: bindings\.text\("[^"]*"\)/, `NEXT_PUBLIC_SITE_URL: bindings.text("${origin}")`)
  .replace(/    domains: \[[^\n]*\],\n/, "")
  .replace(/id: "[a-f0-9-]{32,36}"/g, (_, offset) =>
    `id: "${String(offset + 1).padStart(32, "0")}"`);
if (readerPort) {
  const token = readFileSync(tokenPath, "utf8").trim();
  if (!/^[a-f0-9]{64}$/.test(token)) throw new Error("Invalid isolated reader token");
  config = config.replace("    env: {", `    env: {
      LTS_RECOGNITION_READ_ENABLED: bindings.text("1"),
      LTS_RECOGNITION_READ_ORIGIN: bindings.text("http://127.0.0.1:${readerPort}"),
      LTS_RECOGNITION_READ_TOKEN: bindings.secret(),`);
  write(".dev.vars", read(".dev.vars") + `LTS_RECOGNITION_READ_TOKEN=${token}\n`);
}
write("cloudflare.config.ts", config);
