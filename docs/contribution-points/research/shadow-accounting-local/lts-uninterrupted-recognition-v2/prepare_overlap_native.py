"""Additive scratch-only read-model, publication and native launcher changes."""
from pathlib import Path

def replace(s,old,new):
 if s.count(old)!=1:raise ValueError('Expected unique native V3 anchor: '+old[:120])
 return s.replace(old,new,1)

def edit_model(s):
 s='import { isMarginalRecord, validMarginalRecord } from "./expansion/marginal-public-read.ts";\n'+s
 # TS module imports in the frozen project use extensionless paths; Node 22
 # tests import the exact .ts path. tsconfig permits this via noEmit only if
 # allowImportingTsExtensions is set. Use the same extension in the scratch
 # file with the compiler option added below.
 s=replace(s,'type Band = keyof typeof policy.bands;','type Band = keyof typeof policy.bands | "marginal";')
 s=replace(s,'  schema: "lts.recognition.public.v3"; mathematicalPolicies: MathematicalPolicy[]; expansionPolicies: MathematicalPolicy[];\n}', '''  schema: "lts.recognition.public.v3"; mathematicalPolicies: MathematicalPolicy[]; expansionPolicies: MathematicalPolicy[];
} | {
  schema: "lts.recognition.public.v4"; mathematicalPolicies: MathematicalPolicy[]; expansionPolicies: MathematicalPolicy[]; marginalPolicies: MathematicalPolicy[];
}''')
 s=replace(s,'expansionPolicies: ReadonlyMap<string, string>) {','expansionPolicies: ReadonlyMap<string, string>, marginalPolicies: ReadonlyMap<string, string>) {')
 s=replace(s,'  if (value === null) return !isExpansionRecord(record, null) || validExpansionRecord(record, category, null, ids, expansionPolicies);','  if (value === null) return !isMarginalRecord(record, null) && (!isExpansionRecord(record, null) || validExpansionRecord(record, category, null, ids, expansionPolicies));')
 s=replace(s,'!Object.hasOwn(policy.bands, value.band) ||','(!Object.hasOwn(policy.bands, value.band) && value.band !== "marginal") ||')
 s=replace(s,'  if (isExpansionRecord(record, value.ruleId)) {','''  if (isMarginalRecord(record, value.ruleId) || value.band === "marginal") {
    if (!validMarginalRecord(record, category, value, ids, marginalPolicies)) return false;
  } else if (isExpansionRecord(record, value.ruleId)) {''')
 s=replace(s,'  if (value.band === "exceptional" ? value.amountMinor <= policy.bands.major\n    : value.amountMinor !== policy.bands[value.band as Band]) return false;', '''  if (value.band !== "marginal" && (value.band === "exceptional" ? value.amountMinor <= policy.bands.major
    : value.amountMinor !== policy.bands[value.band as keyof typeof policy.bands])) return false;''')
 s=replace(s,'expansionPolicies: ReadonlyMap<string, string>): value is RecognitionRecord {','expansionPolicies: ReadonlyMap<string, string>, marginalPolicies: ReadonlyMap<string, string>): value is RecognitionRecord {')
 s=replace(s,'return hasValuation(value.valuation, ids, value, value.category.id, mathematicalPolicies, expansionPolicies);','return hasValuation(value.valuation, ids, value, value.category.id, mathematicalPolicies, expansionPolicies, marginalPolicies);')
 s=replace(s,'  if ((!v1 && !v2 && !v3) ||','''  const v4 = shape(value, fields + " mathematicalPolicies expansionPolicies marginalPolicies") && value.schema === "lts.recognition.public.v4";
  if ((!v1 && !v2 && !v3 && !v4) ||''')
 s=replace(s,'  if (v2 || v3) {','  if (v2 || v3 || v4) {')
 s=replace(s,'  if (v3) {\n    if (!Array.isArray(value.expansionPolicies) || value.expansionPolicies.length < 1 ||','  if (v3 || v4) {\n    if (!Array.isArray(value.expansionPolicies) || value.expansionPolicies.length < 1 ||')
 s=replace(s,'  const expires = instant(value.cut.expiresAt);','''  const marginalPolicies = new Map<string, string>();
  if (v4) {
    if (value.mode !== "recognition" || !Array.isArray(value.marginalPolicies) || value.marginalPolicies.length !== 1 ||
        mathematicalPolicies.size + expansionPolicies.size + value.marginalPolicies.length > 15) return null;
    for (const entry of value.marginalPolicies) {
      if (!shape(entry, "revision digest") || entry.revision !== "fixture-e01-marginal-v1" || !kind(entry.digest, digest) ||
          entry.digest === seal.artifactSha256 || mathematicalPolicies.has(entry.digest) || expansionPolicies.has(entry.digest)) return null;
      marginalPolicies.set(entry.digest, entry.revision);
    }
  }
  const expires = instant(value.cut.expiresAt);''')
 s=replace(s,'recordInScope(item, selector, value.mode, mathematicalPolicies, expansionPolicies)','recordInScope(item, selector, value.mode, mathematicalPolicies, expansionPolicies, marginalPolicies)')
 # Preserve the existing mathematical policy-list requirement.
 # Keep the existing minimum mathematical policy list in every version.
 return s

def edit_records(s):
 s=replace(s,'def __init__(self, publication, records, reader_user, token, *, comparison_witnesses=None):','def __init__(self, publication, records, reader_user, token, *, comparison_witnesses=None, already_installed=False):')
 s=replace(s,'        db.psql("-c", "set lts_automated_points.mode=\'shadow\'", "-f", LEGACY_READ)','        if not already_installed:\n            db.psql("-c", "set lts_automated_points.mode=\'shadow\'", "-f", LEGACY_READ)')
 s=replace(s,'            db.psql("-c", "set lts_automated_points.mode=\'shadow\'", "-f", MATHEMATICAL_READ)\n            if getattr(publication, "expansion_reconciler", None) is not None:\n                db.psql("-c", "set lts_automated_points.mode=\'shadow\'", "-f",\n                        MIGRATIONS / "048_recognition_expansion_native_read_shadow.sql")','''            if not already_installed:
                db.psql("-c", "set lts_automated_points.mode='shadow'", "-f", MATHEMATICAL_READ)
                if getattr(publication, "expansion_reconciler", None) is not None:
                    db.psql("-c", "set lts_automated_points.mode='shadow'", "-f",
                            MIGRATIONS / "048_recognition_expansion_native_read_shadow.sql")
                if getattr(publication, "overlap_native", False):
                    db.psql("-c", "set lts_automated_points.mode='shadow'", "-f",
                            MIGRATIONS / "052_recognition_marginal_native_shadow.sql")''')
 s=replace(s,'        expansion_policies = reply.get("expansionPolicies")\n        return 200, {','        expansion_policies = reply.get("expansionPolicies")\n        marginal_policies = reply.get("marginalPolicies")\n        return 200, {')
 s=replace(s,'            "schema": "lts.recognition.public.v3" if expansion_policies else','            "schema": "lts.recognition.public.v4" if marginal_policies else\n                "lts.recognition.public.v3" if expansion_policies else')
 s=replace(s,'            **({"mathematicalPolicies": mathematical_policies or []} if expansion_policies or mathematical_policies else {}),\n            **({"expansionPolicies": expansion_policies} if expansion_policies else {}),','''            **({"mathematicalPolicies": mathematical_policies or []} if marginal_policies or expansion_policies or mathematical_policies else {}),
            **({"expansionPolicies": expansion_policies or []} if marginal_policies or expansion_policies else {}),
            **({"marginalPolicies": marginal_policies} if marginal_policies else {}),''')
 return s

def edit_reconcile(s):
 return replace(s,'        is_expansion = payload.get("purposeId") == "expanded-recognition-shadow"','        is_expansion = payload.get("purposeId") in ("expanded-recognition-shadow", "e01:marginal-shortening-shadow")')

def prepare(root):
 root=Path(root)
 for name,edit in [('lib/recognition/read-model.ts',edit_model),('scripts/recognition-publication/records.py',edit_records),('scripts/recognition-qualification/reconcile.py',edit_reconcile)]:
  p=root/name;p.write_text(edit(p.read_text()))
 # Explicit import of .ts keeps native Node 22 strip-types tests independent of
 # a bundler. noEmit means it is safe for the actual TypeScript build.
 p=root/'tsconfig.json';p.write_text(replace(p.read_text(),'    "noEmit": true,','    "noEmit": true,\n    "allowImportingTsExtensions": true,'))
