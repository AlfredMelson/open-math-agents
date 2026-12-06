import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { sha256 } from "../automated/evaluate.mjs";
import { e01AcceptedRelease } from "../implementation/e01.mjs";
import {
  adaptRepositoryEvidence, readComparableProofArtifacts, readDirectProofPublication, readTransferArtifacts,
} from "../implementation/repository-evidence.mjs";
import { linkLocalizedTransfer } from "../implementation/transfer-link.mjs";

const prepared = new WeakMap();
const legacyCounter = fileURLToPath(new URL("../../../tools/prooflen.py", import.meta.url));
const measureScript = `
import hashlib, json, sys
from pathlib import Path

source = Path(sys.argv[1]).read_bytes()
scope = {}
exec(compile(source, sys.argv[1], "exec"), scope)
incumbent, candidate = [len(scope["strip"](value)) for value in json.load(sys.stdin)]
print(json.dumps([hashlib.sha256(source).hexdigest(), incumbent, candidate, scope["shorter"](incumbent, candidate)]))
`;

function seal(kind, value) {
  const record = Object.freeze({});
  prepared.set(record, { kind, value });
  return record;
}

export function preparedEvidence(kind, record) {
  const entry = prepared.get(record);
  if (entry?.kind !== kind) throw new TypeError("expected locally prepared repository evidence");
  return entry.value;
}

// Generate evidence off the processing path. The exact normal form must still
// match the separately supplied custody manifest at ingestion.
export function prepareCompleteProof(repo, packet) {
  const release = adaptRepositoryEvidence(packet);
  return seal("complete-proof", Object.freeze({ release, scope: readDirectProofPublication(repo, packet.git, release) }));
}

export function prepareProofReplacement(repo, packet) {
  const release = adaptRepositoryEvidence(packet);
  const exact = e01AcceptedRelease(release);
  const comparison = exact ? readComparableProofArtifacts(repo, packet.git) : null;
  if (!comparison) return seal("proof-replacement", Object.freeze({ release, comparison: null }));
  const [metricDigest, incumbentChars, candidateChars, passesLegacyGate] = JSON.parse(execFileSync(
    "python3", ["-I", "-B", "-c", measureScript, legacyCounter], {
      input: JSON.stringify([comparison.incumbent, comparison.candidate]), timeout: 5000, maxBuffer: 1024,
      env: { PATH: process.env.PATH || "/usr/bin:/bin" },
    },
  ));
  if (metricDigest !== sha256(readFileSync(legacyCounter)) || !Number.isSafeInteger(incumbentChars)
      || !Number.isSafeInteger(candidateChars) || typeof passesLegacyGate !== "boolean") {
    throw new Error("Unbound lexical proof measurements");
  }
  const measurements = Object.freeze({ metricDigest, incumbentChars, candidateChars, passesLegacyGate,
    statementDigest: comparison.statementDigest, incumbentDigest: exact.incumbentDigest, candidateDigest: exact.candidateDigest });
  return seal("proof-replacement", Object.freeze({ release, comparison: measurements }));
}

export function prepareMathematicalTransfer(repo, originPacket, downstreamPacket) {
  const origin = adaptRepositoryEvidence(originPacket);
  const use = adaptRepositoryEvidence(downstreamPacket);
  // The validated lexical profile currently covers one repository target.
  const matchingScope = origin.artifact?.path === "statements/oeis-a282504.lean"
    && use.artifact?.path === "proofs/oeis-a282504.lean";
  const artifacts = matchingScope ? readTransferArtifacts(repo, originPacket.git, downstreamPacket.git) : null;
  const link = artifacts ? linkLocalizedTransfer({ ...artifacts, repositoryId: origin.repository.id,
    origin, use, originPr: origin.pr.number, earlier: true }) : null;
  // Exact adoption does not prove original priority or complete accounting history.
  const review = Object.freeze({ originPriority: "unresolved", independence: "different_source_actors",
    historicalOverlap: "unknown", conflictEvidenceDigest: null });
  return seal("transfer", Object.freeze({ origin, use, link: link && Object.freeze(link), review }));
}
