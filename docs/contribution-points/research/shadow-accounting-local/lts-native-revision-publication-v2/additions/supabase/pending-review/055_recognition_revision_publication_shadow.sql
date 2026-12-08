-- Optional, disposable shadow only. Install after 054 and the existing native
-- reader chain (036,044,048,052). No alternate ledger or production endpoint.
-- The scratch preparer inserts an exact 036 stage function, with ONLY the empty
-- allocation aggregation corrected, at the marked anchor below.
begin;
select lts_automated_points.require_shadow();
-- REPLACE_STAGE_EXACT_V1

create function lts_recognition_records.revision_points(p_minor bigint) returns text
language sql immutable strict set search_path=pg_catalog as $$
 select (p_minor/100)::text||'.'||lpad((p_minor%100)::text,2,'0')
$$;

-- Derive the current head and the complete bounded public history in the
-- certified publication cut. No caller-supplied amount, date, or history.
create function lts_recognition_records.revision_history_in_cut(p_work text,p_through bigint)
returns jsonb language sql stable security definer set search_path=pg_catalog,lts_recognition_records as $$
 with chain as materialized (
  select m.digest movement_digest,m.sequence,m.previous_movement_digest,m.valuation_digest,v.facts,
    o.recorded_at,row_number() over(order by m.sequence)-1 as idx,
    lag(m.digest) over(order by m.sequence) as predecessor,
    r.digest as revision_digest,r.wire as revision_wire,r.payload as revision_payload,r.previous_movement as revision_parent,
    a.id as authorization_id,a.evidence_digest as accounting_digest,r.accounting_digest as expected_accounting,
    ra.revision_digest as authorized_revision,
    r.original_movement as revision_origin,v.payload
  from lts_automated_points.movements m
  join lts_automated_points.valuations v on v.digest=m.valuation_digest
  join lts_recognition_delta.events ev on (ev.movement_sequence,ev.movement_digest)=(m.sequence,m.digest)
  join lts_recognition_projection.outbox o on (o.movement_sequence,o.movement_digest)=(m.sequence,m.digest)
  join lts_automated_points.authorizations a on a.id=m.authorization_id
  left join lts_automated_points.expansion_revisions r on r.valuation_digest=v.digest
  left join lts_automated_points.expansion_revision_authorizations ra on ra.authorization_id=a.id
  where m.work_id=p_work and m.purpose_id='expanded-recognition-shadow' and ev.revision<=p_through
 ), decorated as (
  select c.*,case when idx=0 then 'Original hypothetical award' else 'Revision '||idx::text end label,
   revision_points((facts->>'amountMinor')::bigint)||' hypothetical points; allocations: '||coalesce(
    (select string_agg((a.value->>'beneficiaryId')||'='||revision_points((a.value->>'minor')::bigint),', ' order by a.ord)
     from jsonb_array_elements(facts->'allocations') with ordinality a(value,ord)),'none')||'.' detail
  from chain c
 ), original as (select * from chain where idx=0), head as (select * from chain order by sequence desc limit 1),
 audience as (select distinct a.value->>'beneficiaryId' actor from chain c cross join lateral jsonb_array_elements(c.facts->'allocations') a(value)),
 result as (select count(*) n,jsonb_agg(jsonb_build_object('label',label,'detail',detail) order by idx) explanation,
  jsonb_agg(jsonb_build_object('id',movement_digest,'label',label,'summary','Exact movement '||movement_digest||'; valuation '||valuation_digest||'.','url',null) order by idx) evidence
  from decorated)
 select case when result.n between 2 and 7 and (select count(*) from audience) between 1 and 20
   and not exists(select from decorated where char_length(detail)>800 or previous_movement_digest is distinct from predecessor)
   and not exists(select from chain c where lts_automated_points.math_hash(c.payload) is distinct from c.valuation_digest
    or (c.idx>0 and (c.revision_digest is null or c.revision_origin is distinct from original.movement_digest or
     c.revision_parent is distinct from c.predecessor or c.revision_digest is distinct from c.authorized_revision or
     c.accounting_digest is distinct from c.expected_accounting or c.payload is distinct from c.revision_payload or
     lts_automated_points.math_hash(c.revision_wire) is distinct from c.revision_digest)))
   and original.revision_digest is null and original.previous_movement_digest is null
  then jsonb_build_object('originalMovement',original.movement_digest,'headMovement',head.movement_digest,
   'headValuation',head.valuation_digest,'capturedAt',to_char(original.recorded_at at time zone 'UTC','YYYY-MM-DD"T"HH24:MI:SS"Z"'),
   'contributors',(select jsonb_agg(actor order by actor collate "C") from audience),
   'explanation',result.explanation||jsonb_build_array(jsonb_build_object('label','Point status','detail','Synthetic shadow movement. No award was issued.')),
   'evidence',result.evidence) else null end
 from result cross join original cross join head
$$;

-- COPY_EXPANSION_ORIGINAL_CHECK
create or replace function lts_recognition_records.expansion_record_in_cut(candidate jsonb,published lts_recognition_delta.cuts)
returns boolean language plpgsql stable security definer set search_path=pg_catalog,lts_recognition_records as $$
declare history_doc jsonb; head_value jsonb; original_entry jsonb;
begin
 -- If a revision exists in this cut, an original, pending, or stale revision
 -- cannot stand in for it. Preserve all old read paths for unrevised work.
 if not exists(select from lts_automated_points.movements m
  join lts_recognition_delta.events ev on (ev.movement_sequence,ev.movement_digest)=(m.sequence,m.digest)
  join lts_automated_points.expansion_revisions r on r.valuation_digest=m.valuation_digest
  where m.work_id=candidate->>'id' and m.purpose_id='expanded-recognition-shadow' and ev.revision<=published.through_revision) then
   -- A fabricated revision marker must not fall through to the original path.
   if coalesce(candidate->'valuation'->>'band'='reversed' or candidate->'valuation'->'explanation'->0->>'label'='Original hypothetical award',false) then return false;end if;
   return expansion_record_before_revision_publication(candidate,published);
 end if;
 if not exists(select from lts_automated_points.unified_state s join lts_automated_points.unified_cuts c on c.digest=s.active_cut
  join lts_automated_points.expansion_state x on x.active_cut=c.expansion_cut join lts_automated_points.overlap_priority_cuts p on p.unified_cut=c.digest
  where s.singleton and x.fenced) or not lts_automated_points.legacy_bridge_valid() then return false;end if;
 history_doc:=revision_history_in_cut(candidate->>'id',published.through_revision);
 if history_doc is null then return false;end if;
 select v.facts into head_value from lts_automated_points.valuations v where v.digest=history_doc->>'headValuation';
 select e.entry into original_entry from lts_automated_points.unified_origins o
  join lts_automated_points.unified_entries u on u.valuation_digest=o.valuation_digest
  join lts_automated_points.unified_cuts c on c.digest=u.cut_digest
  join lts_automated_points.expansion_cut_entries e on e.cut_digest=c.expansion_cut and e.valuation_digest=o.valuation_digest
  where o.movement_digest=history_doc->>'originalMovement' and o.work_id=candidate->>'id';
 return coalesce(candidate->>'provenance'='synthetic' and candidate->'earned'='false'::jsonb
  and candidate->>'status'='corrected' and candidate->>'accounting'='corrected'
  and candidate->>'id' ~ '^expanded:[a-f0-9]{64}$' and candidate->>'targetId'=original_entry->>'targetId'
  and candidate->'category'->>'id'=original_entry->>'category' and head_value->>'ruleId'='expansion-'||lower(original_entry->>'category')||'-v1'
  and candidate->>'capturedAt'=history_doc->>'capturedAt'
  and exists(select from lts_recognition_delta.publication_policy_sets seal join lts_automated_points.expansion_policies p on p.digest=head_value->>'policyDigest'
   where seal.epoch=published.epoch and seal.scope_digest=published.scope_digest and seal.anchor_digest=published.policy_digest and seal.digest=published.policy_set_digest and p.digest=any(seal.policy_digests))
  and candidate->'valuation'=jsonb_build_object('amountMinor',head_value->'amountMinor','band',head_value->'band','policyRevision',head_value->'policyRevision',
   'policyDigest',head_value->'policyDigest','evidenceDigest',head_value->'evidenceDigest','resultDigest',history_doc->>'headValuation','ruleId',head_value->'ruleId',
   'allocations',(select coalesce(jsonb_agg(jsonb_build_object('contributorId',j.value->>'beneficiaryId','amountMinor',j.value->'minor') order by j.ord),'[]'::jsonb)
    from jsonb_array_elements(head_value->'allocations') with ordinality j(value,ord)), 'explanation',history_doc->'explanation')
  and candidate->'evidence'=history_doc->'evidence'
  and (select jsonb_agg(j.value->>'id' order by (j.value->>'id') collate "C") from jsonb_array_elements(candidate->'contributors') j(value))=history_doc->'contributors'
  and not exists(select from jsonb_array_elements(candidate->'contributors') j(value) where j.value->>'role' is distinct from 'Synthetic beneficiary in recorded history'),false);
end $$;
revoke all on function lts_recognition_records.revision_points(bigint),lts_recognition_records.revision_history_in_cut(text,bigint),
 lts_recognition_records.expansion_record_before_revision_publication(jsonb,lts_recognition_delta.cuts),lts_recognition_records.expansion_record_in_cut(jsonb,lts_recognition_delta.cuts) from public;
commit;
