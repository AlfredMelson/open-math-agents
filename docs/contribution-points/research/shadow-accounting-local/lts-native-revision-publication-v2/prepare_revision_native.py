"""Hash/anchor-checked scratch edits, leaving 036/048/054 bytes unchanged."""
from pathlib import Path
import hashlib

# The frozen source hash is checked against the exact Git blob identity.
STAGE_BLOB="802f465a38b03915307e434cba47b347ebbaa85d"

def replace(s,old,new):
    if s.count(old)!=1:raise ValueError('Expected unique revision-native anchor: '+old[:100])
    return s.replace(old,new,1)

def edit_model(s):
    s='import { isRevisionHistory, validRevisionHistory } from "./expansion/revision-public-read.ts";\n'+s
    s=replace(s,'type Band = keyof typeof policy.bands | "marginal";','type Band = keyof typeof policy.bands | "marginal" | "reversed";')
    return replace(s,'  if (value === null) return !isMarginalRecord(record, null)', '''  if (isRevisionHistory(value)) return validRevisionHistory(record, category, value, ids, expansionPolicies, expansionCategories);
  if (value === null) return !isMarginalRecord(record, null)''')

def edit_reconcile(s):
    s=replace(s,'        require(type(minor) is int and minor > 0 and expected_amount == minor,','''        reversed_expansion = (key[1] == "expanded-recognition-shadow" and payload["band"] == "reversed" and minor == 0)
        require(type(minor) is int and (minor > 0 or reversed_expansion) and expected_amount == minor
                and (payload["band"] != "reversed" or (reversed_expansion and parent is not None)),''')
    s=replace(s,'        require(isinstance(measured, list) and 1 <= len(measured) <= 50, "invalid beneficiary set")','''        require(isinstance(measured, list) and (len(measured) == 0 if reversed_expansion else 1 <= len(measured) <= 50), "invalid beneficiary set")''')
    return replace(s,'        base, remainder = divmod(minor, len(measured))','        base, remainder = (0, 0) if reversed_expansion else divmod(minor, len(measured))')

def edit_detail(s):
    return replace(s,'        <p>Hypothetical shares</p>','''        <p>Hypothetical shares</p>
        {valuation.band === "reversed" && <p>This hypothetical award was fully reversed. No current allocation remains. The original decision and its revisions are retained below.</p>}''')

def generate_sql(root):
    mig=root/'supabase/pending-review';p=mig/'055_recognition_revision_publication_shadow.sql';s=p.read_text()
    frozen=next(mig.glob('036_*.sql')).read_bytes()
    if hashlib.sha1(f'blob {len(frozen)}\0'.encode()+frozen).hexdigest()!=STAGE_BLOB:raise ValueError('Frozen 036 blob differs')
    src=frozen.decode();start=src.index('create function lts_recognition_records.stage(');end=src.index('create function lts_recognition_records.read_page(',start)
    stage=src[start:end].strip()
    stage=replace(stage,'create function lts_recognition_records.stage(', 'create or replace function lts_recognition_records.stage_exact_v1(')
    stage=replace(stage,"select jsonb_agg(jsonb_build_object('contributorId', a->>'beneficiaryId', 'amountMinor', a->'minor') order by ord)","select coalesce(jsonb_agg(jsonb_build_object('contributorId', a->>'beneficiaryId', 'amountMinor', a->'minor') order by ord),'[]'::jsonb)")
    s=replace(s,'-- REPLACE_STAGE_EXACT_V1',stage)
    source=(mig/'048_recognition_expansion_native_read_shadow.sql').read_text();i=source.index('create function lts_recognition_records.expansion_record_in_cut(');j=source.index('alter function lts_recognition_records.stage_reconciled',i)
    orig=source[i:j].strip();orig=replace(orig,'create function lts_recognition_records.expansion_record_in_cut(', 'create function lts_recognition_records.expansion_record_before_revision_publication(')
    p.write_text(replace(s,'-- COPY_EXPANSION_ORIGINAL_CHECK',orig))

def prepare(root):
    root=Path(root)
    for name,edit in [('lib/recognition/read-model.ts',edit_model),('scripts/recognition-qualification/reconcile.py',edit_reconcile),('app/contributions/[workId]/page.tsx',edit_detail)]:
        p=root/name;p.write_text(edit(p.read_text()))
    generate_sql(root)
