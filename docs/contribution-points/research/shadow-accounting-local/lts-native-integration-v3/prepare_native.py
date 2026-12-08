"""Apply reviewed, exact-anchor edits to the immutable frozen source in scratch.
No fuzzy matching, no edits to an original checkout. Use from run_native.py only.
"""
from pathlib import Path
import hashlib
import shutil

HERE=Path(__file__).resolve().parent
PINS={
 'tools/prooflen.py':'989a33b2cd9cbda33b76a0ce6d33d7b39129a264',
 'lib/recognition/read-model.ts':'055dd7853531d14705df01a46bc4fb6756058af1',
 'scripts/recognition-publication/records.py':'715911b48c2cf0d741fbe81cd6151b8f32984178',
 'scripts/recognition-qualification/reconcile.py':'a8170c8f993d40764ee2a82806e1f32ad4a1d609',
 'scripts/recognition-remediation/publication_reconcile.py':'0d6a5aa0903e71ce8716b3d5dbc96b7976d464e0',
 'scripts/recognition-accounting/shadow_publication.py':'9b620ca4668507c3aba118298dcfe11330700223',
 'scripts/recognition-integration/review_service.py':'a07305c4c35dec4e28ad48dc1dbd098d410ea986',
 'scripts/recognition-integration/launch.sh':'d48cdcbe8150b7eefe5f779c9ee06de3c0d1b7ae',
 'app/contributions/guide/page.tsx':'dacecd0a9db4ef0c5156e4229cccbd1d3de9b12d',
}
SQL046='ee737d9ef5fd47e3d26713f20eb8ed52f954fbf5de63ed081520bbf9d818ff6f'
def blob(p):
 b=p.read_bytes();return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def replace(s,old,new):
 if s.count(old)!=1: raise ValueError(f'Expected unique frozen anchor: {old[:120]}')
 return s.replace(old,new,1)
def edit_read_model(s):
 s=(HERE/'read-model-expansion.ts.inc').read_text()+'\n'+s
 s=replace(s,'  schema: "lts.recognition.public.v2"; mathematicalPolicies: MathematicalPolicy[];\n}', '''  schema: "lts.recognition.public.v2"; mathematicalPolicies: MathematicalPolicy[];
} | {
  schema: "lts.recognition.public.v3"; mathematicalPolicies: MathematicalPolicy[]; expansionPolicies: MathematicalPolicy[];
}''')
 s=replace(s,'  mathematicalPolicies: ReadonlyMap<string, string>) {\n  if (value === null) return true;', '''  mathematicalPolicies: ReadonlyMap<string, string>, expansionPolicies: ReadonlyMap<string, string>) {
  if (value === null) return !isExpansionRecord(record, null) || validExpansionRecord(record, category, null, ids, expansionPolicies);''')
 s=replace(s,'  if (value.ruleId === mathematicalRule) {','''  if (isExpansionRecord(record, value.ruleId)) {
    if (!validExpansionRecord(record, category, value, ids, expansionPolicies)) return false;
  } else if (value.ruleId === mathematicalRule) {''')
 s=replace(s,'  mathematicalPolicies: ReadonlyMap<string, string>): value is RecognitionRecord {','  mathematicalPolicies: ReadonlyMap<string, string>, expansionPolicies: ReadonlyMap<string, string>): value is RecognitionRecord {')
 s=replace(s,'return hasValuation(value.valuation, ids, value, value.category.id, mathematicalPolicies);','return hasValuation(value.valuation, ids, value, value.category.id, mathematicalPolicies, expansionPolicies);')
 s=replace(s,'  if ((!v1 && !v2) ||','''  const v3 = shape(value, fields + " mathematicalPolicies expansionPolicies") && value.schema === "lts.recognition.public.v3";
  if ((!v1 && !v2 && !v3) ||''')
 s=replace(s,'  if (v2) {','  if (v2 || v3) {')
 s=replace(s,'  const expires = instant(value.cut.expiresAt);','''  const expansionPolicies = new Map<string, string>();
  if (v3) {
    if (!Array.isArray(value.expansionPolicies) || value.expansionPolicies.length < 1 ||
        value.expansionPolicies.length + mathematicalPolicies.size > 15) return null;
    const revisions = new Set<string>();
    for (const entry of value.expansionPolicies) {
      if (!shape(entry, "revision digest") || !kind(entry.revision, /^[a-z0-9][a-z0-9.-]{0,79}$/u) ||
          !kind(entry.digest, digest) || entry.digest === seal.artifactSha256 || mathematicalPolicies.has(entry.digest) ||
          expansionPolicies.has(entry.digest) || revisions.has(entry.revision)) return null;
      expansionPolicies.set(entry.digest, entry.revision);
      revisions.add(entry.revision);
    }
  }
  const expires = instant(value.cut.expiresAt);''')
 s=replace(s,'recordInScope(item, selector, value.mode, mathematicalPolicies)','recordInScope(item, selector, value.mode, mathematicalPolicies, expansionPolicies)')
 return s

def edit_reconcile(s):
 s=replace(s,'def reconcile(movements, policies, *, mathematical_amount=None):','def reconcile(movements, policies, *, mathematical_amount=None, expansion_amount=None):')
 s=replace(s,'''        require(set(payload) == {"policyId", "policyRevision", "policyDigest", "evidenceDigest", "ruleId",
                                 "workId", "purposeId", "band", "amountMinor", "allocations"},
                "invalid published valuation shape")''','''        is_expansion = payload.get("purposeId") == "expanded-recognition-shadow"
        fields = {"policyId", "policyRevision", "policyDigest", "evidenceDigest", "ruleId",
                  "workId", "purposeId", "band", "amountMinor", "allocations"}
        if is_expansion:
            require(expansion_amount is not None, "expansion award requires independent cut replay")
            fields |= {"achievementDigest", "newUnits"}
        require(set(payload) == fields, "invalid published valuation shape")''')
 s=replace(s,'        if key[1] == E02_PURPOSE and policy[-1] == E02_RULE:', '''        if is_expansion:
            expected_amount = expansion_amount(row, payload)
        elif key[1] == E02_PURPOSE and policy[-1] == E02_RULE:''')
 s=replace(s,'            entitlement = hash_text(json.dumps([*key, beneficiary], separators=(",", ":")))','''            entitlement_parts = ["lts.expansion.entitlement.v1", key[0], beneficiary] if is_expansion else [*key, beneficiary]
            entitlement = hash_text(json.dumps(entitlement_parts, separators=(",", ":")))''')
 return s

def edit_publication_reconcile(s):
 s=replace(s,'def verify(cut, base, sources, activity, policies, *, mathematical_policies=None):','def verify(cut, base, sources, activity, policies, *, mathematical_policies=None, expansion_amount=None):')
 return replace(s,'expected = trc1.independent.reconcile(sources, policies, mathematical_amount=math_validator)','expected = trc1.independent.reconcile(sources, policies, mathematical_amount=math_validator, expansion_amount=expansion_amount)')

def edit_shadow_publication(s):
 return replace(s,'''            receipt, activity_digest = reconciler.verify(cut, self.previous, source, activity, self.policies,
                                                         mathematical_policies=self.mathematical_policies)''','''            expansion_amount = None
            if getattr(self, "expansion_reconciler", None) is not None:
                expansion_amount = self.expansion_reconciler(source, cut)
            receipt, activity_digest = reconciler.verify(cut, self.previous, source, activity, self.policies,
                                                         mathematical_policies=self.mathematical_policies,
                                                         expansion_amount=expansion_amount)''')

def edit_records(s):
 s=replace(s,'            action = "stage_reconciled"','''            if getattr(publication, "expansion_reconciler", None) is not None:
                db.psql("-c", "set lts_automated_points.mode='shadow'", "-f",
                        MIGRATIONS / "048_recognition_expansion_native_read_shadow.sql")
            action = "stage_reconciled"''')
 s=replace(s,'''        mathematical_policies = reply.get("mathematicalPolicies")
        return 200, {
            "schema": "lts.recognition.public.v2" if mathematical_policies else "lts.recognition.public.v1",
            **({"mathematicalPolicies": mathematical_policies} if mathematical_policies else {}),''','''        mathematical_policies = reply.get("mathematicalPolicies")
        expansion_policies = reply.get("expansionPolicies")
        return 200, {
            "schema": "lts.recognition.public.v3" if expansion_policies else
                "lts.recognition.public.v2" if mathematical_policies else "lts.recognition.public.v1",
            **({"mathematicalPolicies": mathematical_policies or []} if expansion_policies or mathematical_policies else {}),
            **({"expansionPolicies": expansion_policies} if expansion_policies else {}),''')
 return s

def edit_review_service(s):
 s=replace(s,'def review_publication(scratch, postgres, node, *, mathematical_fixture="--native"):','def review_publication(scratch, postgres, node, *, mathematical_fixture="--native", expansion=False):')
 s=replace(s,'        token = secrets.token_hex(32)','''        if expansion:
            sys.path.insert(0, str(ROOT / "scripts/recognition-expansion"))
            from native_publication import append_expansion
            records, added = append_expansion(publication, scratch, node, records, benchmark, mathematics, dict(allocations))
            expected_movements += added
        token = secrets.token_hex(32)''')
 return replace(s,'    with review_publication(scratch, postgres, node) as (reader, publication, records, moves):','    with review_publication(scratch, postgres, node, expansion=os.environ.get("LTS_EXPANSION_NATIVE") == "1") as (reader, publication, records, moves):')

def edit_launcher(s):
 s=replace(s,'tests/fixtures/recognition-mathematical-lifecycle.mjs \\', 'tests/fixtures/recognition-mathematical-lifecycle.mjs tests/fixtures/recognition-expansion-fixtures.mjs tests/fixtures/recognition-expansion-journal.mjs tests/fixtures/recognition-submission-priority-fixtures.mjs tests/fixtures/recognition-expansion-native-evidence.mjs \\')
 s=replace(s,'if [ "$attempt" -ge 60 ] || ! kill -0 "$reader_pid"','if [ "$attempt" -ge 240 ] || ! kill -0 "$reader_pid"')
 return replace(s,'/usr/bin/env -i PATH=/usr/bin:/bin "$python_bin" -B "$harness/review_service.py"','/usr/bin/env -i PATH=/usr/bin:/bin LTS_EXPANSION_NATIVE="${LTS_EXPANSION_NATIVE:-0}" "$python_bin" -B "$harness/review_service.py"')

def edit_guide(s):
 # This describes implementation scope, not production activation or a separate award.
 return replace(s,'The proposal covers 52 work types. The local preview shows hypothetical checking-efficiency valuations and reconciled synthetic examples of a complete proof, disproof, partial result, reusable lemma and research transfer. The examples include an Exceptional calculation. Live Contribution Points awards remain disabled.',
 'The proposal covers 52 work types. The expansion review adds candidate automated rules for 45 further types to the original mathematical, research-transfer and efficiency rule families. A06 and C02 share the partial-result and transfer families respectively; an equivalent description cannot create another award. All examples are hypothetical synthetic evidence, not calibrated awards. Live Contribution Points awards remain disabled. The proposed submission-priority policy uses the earliest independently authenticated admission of the exact eligible contribution, not its later checking or merging time. Unverified or ambiguous earlier submissions may hold priority. For a shorter Lean proof, the proposed E01 route values the newly verified reduction against the prior comparable best length, preserving the statement, assurance, and earlier credit. These candidate rules require separate calibration and approval; existing Solution Points rules are unchanged.')

EDITS={'lib/recognition/read-model.ts':edit_read_model,
 'scripts/recognition-publication/records.py':edit_records,
 'scripts/recognition-qualification/reconcile.py':edit_reconcile,
 'scripts/recognition-remediation/publication_reconcile.py':edit_publication_reconcile,
 'scripts/recognition-accounting/shadow_publication.py':edit_shadow_publication,
 'scripts/recognition-integration/review_service.py':edit_review_service,
 'scripts/recognition-integration/launch.sh':edit_launcher,
 'app/contributions/guide/page.tsx':edit_guide}

def edit_fixture(s):
 # The v2 fixture remains the default. Add the native case only in this scratch tree.
 s=replace(s,"'second','empty','late-alias'].includes(mode)","'second','empty','late-alias','native'].includes(mode)")
 s=replace(s,'const w=world();', '''const nativeFixture=mode==='native'?nativeEvidence():null;
const w=nativeFixture?.w??world();''')
 s="import { nativeEvidence } from './recognition-expansion-native-evidence.mjs';\nimport { writeFileSync } from 'node:fs';\n"+s
 s=replace(s,'const packets=categories.map(category=>makePacket(w,category,{','const packets=nativeFixture?.packets??categories.map(category=>makePacket(w,category,{')
 s=replace(s,'  console.log(JSON.stringify(audit.journalInput));', '''  if(nativeFixture&&process.argv[4])writeFileSync(process.argv[4],JSON.stringify({...nativeFixture.audit,bundleDigest:audit.journalInput.digest}),{flag:'wx',mode:0o600});
  console.log(JSON.stringify(audit.journalInput));''')
 s=replace(s,"mode==='all'||mode==='empty'?", "mode==='all'||mode==='empty'||mode==='native'?")
 s=replace(s,"...(mode==='correction'?", "...(mode==='native'?{beneficiaries:['github:18446744073709551614','github:18446744073709551615']}:{}),\n  ...(mode==='correction'?")
 return s

def prepare(root):
 root=Path(root)
 for file,expected in PINS.items():
  if blob(root/file)!=expected: raise ValueError('Frozen native dependency changed: '+file)
 sql=root/'supabase/pending-review/046_recognition_expansion_journal_shadow.sql'
 if hashlib.sha256(sql.read_bytes()).hexdigest()!=SQL046: raise ValueError('Expected the qualified v2 migration 046 bytes')
 fixture=root/'tests/fixtures/recognition-expansion-journal.mjs'
 fixture.write_text(edit_fixture(fixture.read_text()))
 for file,func in EDITS.items():
  p=root/file;p.write_text(func(p.read_text()))
 for file in sorted((HERE/'additions').rglob('*')):
  if file.is_file() and '__pycache__' not in file.parts:
   dest=root/file.relative_to(HERE/'additions');dest.parent.mkdir(parents=True,exist_ok=True)
   if dest.exists():raise ValueError('Unexpected existing native addition: '+str(dest))
   shutil.copyfile(file,dest)
