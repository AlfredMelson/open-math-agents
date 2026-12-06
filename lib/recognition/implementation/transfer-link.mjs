import { createHash } from "node:crypto";

const sha = value => createHash("sha256").update(value).digest("hex");

// Small lexical check for the pinned Lean profile, not a general Lean parser. A reference in a
// comment or a string is never mathematical implementation evidence.
function executableText(source) {
  let block = 0;
  let string = false;
  let line = false;
  let out = "";
  for (let at = 0; at < source.length; at++) {
    const char = source[at];
    const pair = source.slice(at, at + 2);
    if (line) {
      if (char === "\n") { line = false; out += "\n"; }
    } else if (block) {
      if (pair === "/-") { block++; at++; }
      else if (pair === "-/") { block--; at++; }
      else if (char === "\n") out += "\n";
    } else if (string) {
      if (char === "\\" && at + 1 < source.length) at++;
      else if (char === '"') string = false;
    } else if (pair === "--") {
      line = true;
      at++;
    } else if (pair === "/-") {
      block = 1;
      at++;
      out += " ";
    } else if (char === '"') {
      string = true;
      out += " ";
    } else out += char;
  }
  return (block || string) ? null : out;
}

const effect = sha(JSON.stringify([
  "centered polygonal and square representations", "residue-class choice of number of summands",
  "decompose (n-3) into a quotient and remainder modulo k", "represent the quotient with three triangular terms",
  "pad by remainder-many ones", "scope k >= 3 in the same formal result",
]));

const linesNeeded = [
  "let t := (n - 3) / k", "let r := (n - 3) % k",
  "obtain ⟨a,b,c,hs⟩ := htri t", "let terms : Fin 3 → ℕ := ![f a, f b, f c]",
  "obtain ⟨padded, hmem, htotal⟩ := centered_add_ones terms hterms r",
  "exact ⟨3+r, padded, by omega, hmem, by omega⟩",
];

export function linkLocalizedTransfer({ sourceText, downstreamText, repositoryId, origin, use, originPr, earlier }) {
  if (typeof sourceText !== "string" || typeof downstreamText !== "string"
      || origin?.pr?.number !== originPr || repositoryId !== origin?.repository?.id || repositoryId !== use?.repository?.id
      || sha(sourceText) !== origin?.artifact?.sha256 || sha(downstreamText) !== use?.artifact?.sha256
      || origin.artifact.path !== "statements/oeis-a282504.lean" || use.artifact.path !== "proofs/oeis-a282504.lean") return null;
  const credit = [...sourceText.matchAll(/^Credit: @([a-z0-9][a-z0-9-]{0,38})$/gm)];
  const note = [...sourceText.matchAll(
    /^Note: (a sum of `i` centered k-gonal numbers[^]*?)(?= They are stated here as the entry states them\.)/gm)];
  const adoption = [...downstreamText.matchAll(
    /^The choice of the number of summands and the application of Gauss's triangular-number\ntheorem follow @([a-z0-9][a-z0-9-]{0,38})'s note in the merged statement \(PR #(\d+)\)\.$/gm)];
  if (credit.length !== 1 || note.length !== 1 || adoption.length !== 1
      || credit[0][1] !== adoption[0][1] || Number(adoption[0][2]) !== originPr
      || credit[0][1] !== origin.roles.submitter?.observedLogin.toLowerCase()
      || note[0][1].length > 700 || !note[0][1].includes("according to `n mod k`")
      || !note[0][1].includes("Gauss's Eureka theorem")
      || use.verification.formalDeclaration !== "OMA.S_oeis_a282504.main") return null;

  const lean = executableText(downstreamText);
  if (!lean || !/^import OMAStatements\.S_oeis_a282504$/m.test(lean)) return null;
  const declarations = lean.split(/\n(?:private )?theorem /);
  const localLemma = declarations.filter(declaration => declaration.startsWith("all_centered_polygonal\n"));
  const assembly = declarations.filter(declaration => declaration.startsWith("oma_centered_general_finish\n"));
  const main = declarations.filter(declaration => declaration.startsWith("OMA.solution : type_of% @OMA.S_oeis_a282504.main :="));
  if (localLemma.length !== 1 || assembly.length !== 1 || main.length !== 1
      || !linesNeeded.every(line => localLemma[0].split("\n").some(text => text.trim() === line))
      || !assembly[0].split("\n").some(line => line.trim() === "refine ⟨?_, all_centered_polygonal htri⟩")
      || !main[0].split("\n").some(line => line.trim() ===
         "oma_centered_general_finish (oma_triangular_three CenteredPolygonalLegendre.threeSquaresNat)")) return null;

  return { protocol: "localized-quotient-remainder-v1", repositoryId, effect, target: "oeis-a282504",
    originDigest: origin.artifact.sha256, useDigest: use.artifact.sha256,
    attributedActor: origin.roles.submitter.providerAccountId, originIsAncestorOfSubmittedUse: earlier === true,
    attribution: "explicit-bound-origin", implementation: "corroborated-in-accepted-derivation",
    scope: "verified-local-proof-construction" };
}
