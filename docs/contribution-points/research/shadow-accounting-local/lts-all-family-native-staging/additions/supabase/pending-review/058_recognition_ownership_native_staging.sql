-- Disposable native projection rehearsal: NO publication cut/certificate.
-- Installs after 036 and 057 only in the independently audited shadow scenario.
begin;
select lts_automated_points.require_shadow();
select lts_automated_points.expansion_assert(not exists(select from lts_recognition_delta.cuts)
  and (select withdrawn from lts_recognition_projection.publication where singleton), 'native ownership stage requires fenced publication');
-- All staging in this isolated rehearsal is owner-only and exact-census gated.
revoke execute on function lts_recognition_records.stage(text,text,text,text) from lts_recognition_snapshot_custodian;

create function lts_recognition_records.ownership_stage_document(p_cut text,p_checkpoint text,p_math jsonb) returns jsonb
language plpgsql stable security invoker set search_path=pg_catalog,lts_recognition_records as $$
#variable_conflict error
declare
 source_doc jsonb; source_record jsonb; current_value jsonb; history_entry jsonb; history_value jsonb;
 result_items jsonb:='[]'::jsonb; history_explanation jsonb; history_evidence jsonb; allocation_doc jsonb; contributor_doc jsonb;
 cat_id text; cat_title text; purpose_key text; work_key text; rule_key text; original_digest text;
 decision_doc jsonb; comparison_wire text; comparison_doc jsonb; comparison_relation text; comparison_route text;
 label_text text; detail_text text; share_text text; movement_key text; valuation_key text; history_index integer;
 math_count integer:=0; actor_ids jsonb; policy_keys jsonb;
 category_names constant jsonb:=$names${
  "A02": "Formalization of known mathematical theorem",
  "A05": "Proof of registered reduction step",
  "A07": "Improved bound or strengthened result",
  "A08": "Counterexample to intermediate claim",
  "A09": "Useful equivalence or transformation",
  "A10": "Independent proof via a new technique",
  "A11": "Generalization",
  "B01": "Faithful new formal statement",
  "B02": "Sound reduction",
  "B03": "Adopted research plan",
  "B04": "Identification of critical missing lemmas",
  "B05": "Better mathematical strategy",
  "B06": "Integration or proof-assembly work",
  "B07": "Reusable definitions and formal interfaces",
  "C01": "Discovery that a problem was already solved",
  "C03": "Identification of applicable Mathlib lemma",
  "C04": "Discovery of reusable existing formal proof",
  "C05": "Extraction of technique from research paper",
  "C06": "Useful negative result or dead end",
  "C08": "Related results that advance the work",
  "D01": "Statement fidelity check",
  "D02": "Novelty check",
  "D03": "Independent confirmation",
  "D04": "Upheld objection or correction",
  "D05": "Identification of misstated problem",
  "D06": "Identification of proof loophole or invalid claim",
  "D07": "Corrected formalization",
  "D08": "Reproduction of material verification failure",
  "D09": "Resolution of checker discrepancy",
  "D10": "Systemic integrity issue",
  "E01": "Meaningfully shorter proof",
  "E03": "Reduced memory usage",
  "E04": "Removal of unnecessary imports/dependencies",
  "E05": "More robust proof under supported toolchain",
  "E06": "Reusable technique or tooling adopted across targets",
  "F01": "Valuable new problem proposal",
  "F02": "Duplicate or incorrect catalogue entry",
  "F03": "Catalogue references/metadata repair",
  "F04": "Mathematical exposition or write-up",
  "F05": "Substantive correction of write-up",
  "F06": "Mathematical tooling or reusable datasets",
  "F07": "Checker, queue and infrastructure improvements",
  "F08": "Important bug, security or integrity finding",
  "F09": "Documentation, reproducibility or accessibility improvement",
  "F10": "Other valuable work, including applicable non-Lean programmes"
}$names$::jsonb;
begin
 perform lts_automated_points.require_shadow();
 perform lts_automated_points.expansion_assert(jsonb_typeof(p_math)='object' and octet_length(p_math::text)<=500000,'invalid native mathematical witness census');
 source_doc:=lts_automated_points.ownership_read_rehearsal(p_cut,p_checkpoint);
 for source_record in select j.item from jsonb_array_elements(source_doc->'records') with ordinality j(item,ord) order by j.ord loop
  current_value:=source_record->'current';purpose_key:=source_record->>'purposeId';work_key:=source_record->>'workId';rule_key:=current_value->>'ruleId';
  if purpose_key='expanded-recognition-shadow' then
   cat_id:=upper(substring(rule_key from '^expansion-([a-f][0-9]{2})-v1$'));cat_title:=category_names->>cat_id;
   perform lts_automated_points.expansion_assert(work_key~'^expanded:[a-f0-9]{64}$' and cat_title is not null,'invalid native expansion category');
  elsif purpose_key='e02:checking-efficiency' then
   cat_id:='E02';cat_title:='Checking efficiency';
   perform lts_automated_points.expansion_assert(work_key~'^e02:[a-f0-9]{64}$' and rule_key='E02-matched-cpu-v1','invalid native efficiency category');
  elsif purpose_key='e01:marginal-shortening-shadow' then
   cat_id:='E01';cat_title:=category_names->>cat_id;
   perform lts_automated_points.expansion_assert(work_key~'^e01m:[a-f0-9]{64}$' and rule_key='e01-marginal-cumulative-v1' and current_value->>'band'='marginal','invalid native marginal category');
  elsif purpose_key='mathematical:verified-impact' then
   math_count:=math_count+1;original_digest:=source_record->'history'->0->'valuation'->>'resultDigest';
   comparison_wire:=p_math->>work_key;
   perform lts_automated_points.expansion_assert(work_key~'^mathematical:[a-f0-9]{64}$' and rule_key='mathematical-verified-units-v1'
    and jsonb_typeof(p_math->work_key)='string' and octet_length(comparison_wire)<=20000,'invalid native mathematical witness');
   -- Recover the ORIGINAL family binding, not a fictional binding for the corrected valuation.
   select (entry_row.entry->>'decision')::jsonb into strict decision_doc
   from lts_automated_points.movements movement_row
   join lts_automated_points.authorizations auth_row on auth_row.id=movement_row.authorization_id
   join lts_automated_points.mathematical_bindings binding_row on (binding_row.valuation_digest,binding_row.accounting_digest)=(movement_row.valuation_digest,auth_row.evidence_digest)
   join lts_automated_points.mathematical_cut_entries entry_row on (entry_row.cut_digest,entry_row.decision_digest)=(binding_row.cut_digest,binding_row.decision_digest)
   where movement_row.valuation_digest=original_digest and movement_row.work_id=work_key and movement_row.previous_movement_digest is null;
   comparison_doc:=comparison_wire::jsonb;comparison_relation:=comparison_doc->>3;comparison_route:=comparison_doc->>2;
   perform lts_automated_points.expansion_assert(lts_automated_points.math_hash(comparison_wire)=decision_doc->>'comparisonDigest'
    and jsonb_typeof(comparison_doc)='array' and comparison_doc->>0='lts.mathematical-normalized-comparison.v1'
    and comparison_doc->>1=decision_doc->>'scopeDigest' and comparison_route=decision_doc->>'route','native mathematical comparison differs');
   cat_id:=case comparison_route when 'complete-proof' then 'A01' when 'partial-result' then 'A03' when 'reusable-lemma' then 'A04' when 'research-transfer' then 'C07' end;
   cat_title:=case when comparison_route='complete-proof' and comparison_relation='proves-exact-claim' then 'Complete proof'
    when comparison_route='complete-proof' and comparison_relation='refutes-exact-claim' then 'Complete disproof'
    when comparison_route='partial-result' and comparison_relation='establishes-proper-subscope' then 'Partial result'
    when comparison_route='reusable-lemma' and comparison_relation='discharges-verified-obligations' then 'Reusable lemma'
    when comparison_route='research-transfer' and comparison_relation='independently-discharge-by-verified-transfer' then 'Research transfer' end;
   perform lts_automated_points.expansion_assert(cat_id is not null and cat_title is not null,'unsupported native mathematical category');
  else raise exception 'unsupported native ownership purpose';end if;
  history_explanation:='[]'::jsonb;history_evidence:='[]'::jsonb;history_index:=0;
  for history_entry in select j.item from jsonb_array_elements(source_record->'history') with ordinality j(item,ord) order by j.ord loop
   history_value:=history_entry->'valuation';movement_key:=history_entry->>'movementDigest';valuation_key:=history_value->>'resultDigest';
   label_text:=case history_index when 0 then 'Original ownership allocation' when 1 then 'Corrected ownership allocation' end;
   perform lts_automated_points.expansion_assert(label_text is not null and jsonb_array_length(history_value->'allocations') between 1 and 20,'native history outside bounds');
   select string_agg((j.item->>'beneficiaryId')||'='||((j.item->>'minor')::bigint/100)::text||'.'||lpad(((j.item->>'minor')::bigint%100)::text,2,'0'),', ' order by j.ord)
    into share_text from jsonb_array_elements(history_value->'allocations') with ordinality j(item,ord);
   detail_text:=((history_value->>'amountMinor')::bigint/100)::text||'.'||lpad(((history_value->>'amountMinor')::bigint%100)::text,2,'0')||' hypothetical points; allocations: '||share_text||'.';
   perform lts_automated_points.expansion_assert(char_length(detail_text)<=800,'native history exceeds text bound');
   history_explanation:=history_explanation||jsonb_build_array(jsonb_build_object('label',label_text,'detail',detail_text));
   history_evidence:=history_evidence||jsonb_build_array(jsonb_build_object('id',movement_key,'label',label_text,'summary','Exact movement '||movement_key||'; valuation '||valuation_key||'.','url',null));
   history_index:=history_index+1;
  end loop;
  select jsonb_agg(jsonb_build_object('contributorId',j.item->>'beneficiaryId','amountMinor',j.item->'minor') order by j.ord),
   jsonb_agg(jsonb_build_object('id',j.item->>'beneficiaryId','handle','fixture-'||substring(j.item->>'beneficiaryId' from 8),'role','Current synthetic beneficiary') order by j.ord)
   into allocation_doc,contributor_doc from jsonb_array_elements(current_value->'allocations') with ordinality j(item,ord);
  result_items:=result_items||jsonb_build_array(jsonb_build_object('id',work_key,'targetId',source_record->>'targetId','title',cat_title,
    'summary','Synthetic ownership rehearsal. Historical allocations are decision records, not current balances. No award was issued.',
    'category',jsonb_build_object('id',cat_id,'title',cat_title),'capturedAt',source_record->>'capturedAt','status',source_record->>'status','provenance','synthetic',
    'contributors',contributor_doc,'evidence',history_evidence,'valuation',(current_value-'allocations')||jsonb_build_object('allocations',allocation_doc,
      'explanation',history_explanation||jsonb_build_array(jsonb_build_object('label','Point status','detail','Synthetic shadow movement. No award was issued.'))),
    'accounting',case history_index when 2 then 'corrected' else 'disabled' end,'earned',false));
 end loop;
 perform lts_automated_points.expansion_assert(math_count=(select count(*) from jsonb_object_keys(p_math)),'native mathematical witness census differs');
 select jsonb_agg(q.actor_id order by q.actor_id collate "C") into actor_ids from (
  select distinct a.item->>'beneficiaryId' actor_id from jsonb_array_elements(source_doc->'records') r(item)
   cross join lateral jsonb_array_elements(r.item->'history') h(item)
   cross join lateral jsonb_array_elements(h.item->'valuation'->'allocations') a(item)) q;
 select jsonb_agg(q.policy_digest) into policy_keys from (select distinct r.item->'current'->>'policyDigest' policy_digest from jsonb_array_elements(source_doc->'records') r(item) where r.item->>'purposeId'='e02:checking-efficiency') q;
 perform lts_automated_points.expansion_assert(jsonb_array_length(policy_keys)=1,'native policy anchor differs');
 return jsonb_build_object('records',result_items,'audience',actor_ids,'policy',policy_keys->>0,'earned',false,'publicationAuthorized',false);
end $$;

create function lts_recognition_records.stage_ownership_rehearsal(p_cut text,p_checkpoint text,p_scope text,p_policy text,p_audience text,p_payload text,p_math text) returns boolean
language plpgsql security invoker set search_path=pg_catalog,lts_recognition_records as $$
#variable_conflict error
declare expected_doc jsonb;
begin
 perform lts_automated_points.require_shadow();
 perform lts_automated_points.expansion_assert(p_payload is not null and octet_length(p_payload)<=4000000 and p_audience is not null and octet_length(p_audience)<=16000 and p_math is not null and octet_length(p_math)<=500000,'native ownership stage exceeds bounds');
 expected_doc:=ownership_stage_document(p_cut,p_checkpoint,p_math::jsonb);
 perform lts_automated_points.expansion_assert(p_payload::jsonb=expected_doc->'records' and p_audience::jsonb=expected_doc->'audience' and p_policy=expected_doc->>'policy','native ownership stage differs from exact journal projection');
 -- Reuse the frozen native stage: byte-level scope hash, exact journaled value,
 -- real records table and actual contributor index. No alternate publication authority.
 return stage(p_scope,p_policy,p_audience,p_payload);
end $$;
revoke all on function lts_recognition_records.ownership_stage_document(text,text,jsonb),lts_recognition_records.stage_ownership_rehearsal(text,text,text,text,text,text,text) from public;
commit;
