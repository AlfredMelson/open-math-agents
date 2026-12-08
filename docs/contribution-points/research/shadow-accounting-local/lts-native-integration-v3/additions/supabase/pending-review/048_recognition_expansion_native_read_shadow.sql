-- Extend the frozen indexed reader. Only exact, reconciled, synthetic expansion records.
begin;
select lts_automated_points.require_shadow();
create function lts_recognition_records.is_expansion(candidate jsonb) returns boolean
language sql immutable set search_path=pg_catalog as $$
 select coalesce(candidate->>'id' like 'expanded:%' or candidate->'valuation'->>'ruleId' like 'expansion-%',false)
$$;
create function lts_recognition_records.expansion_record_in_cut(candidate jsonb, published lts_recognition_delta.cuts)
returns boolean language sql stable security definer set search_path=pg_catalog as $$
 select coalesce(candidate->>'provenance'='synthetic' and candidate->'earned'='false'::jsonb
    and candidate->>'id' ~ '^expanded:[a-f0-9]{64}$'
    and lts_automated_points.expansion_engine(candidate->'category'->>'id') is not null
    and exists(select from lts_automated_points.expansion_state where singleton and fenced and active_cut is not null)
    and case when candidate->'valuation'='null'::jsonb then
        candidate->>'status' in ('pending','recorded','held','equivalent')
        and candidate->>'accounting' in ('unresolved','held','equivalent','disabled')
    else exists (
        select from lts_recognition_delta.publication_policy_sets seal
        join lts_automated_points.valuations value on value.digest=candidate->'valuation'->>'resultDigest'
        join lts_automated_points.expansion_policies policy on policy.digest=value.facts->>'policyDigest'
        join lts_automated_points.movements movement on movement.valuation_digest=value.digest
        join lts_recognition_delta.events event on (event.movement_sequence,event.movement_digest)=(movement.sequence,movement.digest)
        join lts_automated_points.expansion_authorization_cuts binding on binding.authorization_id=movement.authorization_id
        join lts_automated_points.expansion_cut_entries entry on (entry.cut_digest,entry.work_id)=(binding.cut_digest,binding.work_id)
        where seal.epoch=published.epoch and seal.scope_digest=published.scope_digest
          and seal.anchor_digest=published.policy_digest and seal.digest=published.policy_set_digest
          and policy.digest=any(seal.policy_digests)
          and value.work_id=candidate->>'id' and value.purpose_id='expanded-recognition-shadow'
          and entry.valuation_digest=value.digest and entry.entry->'valuation'=value.facts
          and event.revision<=published.through_revision
          and entry.entry->>'targetId'=candidate->>'targetId'
          and entry.entry->>'category'=candidate->'category'->>'id'
          and value.facts->>'ruleId'='expansion-'||lower(entry.entry->>'category')||'-v1'
          and ((movement.previous_movement_digest is null and candidate->>'status'='recognized' and candidate->>'accounting'='disabled')
             or (movement.previous_movement_digest is not null and candidate->>'status'='corrected' and candidate->>'accounting'='corrected'))
          and (candidate->'valuation') - 'explanation'::text = jsonb_build_object(
              'amountMinor',value.facts->'amountMinor','band',value.facts->'band',
              'policyRevision',value.facts->'policyRevision','policyDigest',value.facts->'policyDigest',
              'evidenceDigest',value.facts->'evidenceDigest','resultDigest',value.digest,'ruleId',value.facts->'ruleId',
              'allocations',(select jsonb_agg(jsonb_build_object('contributorId',a->>'beneficiaryId','amountMinor',a->'minor') order by ord)
                from jsonb_array_elements(value.facts->'allocations') with ordinality x(a,ord)))
          and (select jsonb_agg(person->>'id' order by (person->>'id') collate "C") from jsonb_array_elements(candidate->'contributors') x(person))
             = (select jsonb_agg(a->>'beneficiaryId' order by (a->>'beneficiaryId') collate "C") from jsonb_array_elements(value.facts->'allocations') x(a))
          and not exists(select from lts_automated_points.movements newer
              join lts_recognition_delta.events included on (included.movement_sequence,included.movement_digest)=(newer.sequence,newer.digest)
              where (newer.work_id,newer.purpose_id)=(movement.work_id,movement.purpose_id)
                and newer.sequence>movement.sequence and included.revision<=published.through_revision)
          -- Every numeric record must be backed by an original/correction in the actual cut.
    ) end,false)
$$;
alter function lts_recognition_records.stage_reconciled(text,text,text,text,text) rename to stage_reconciled_without_expansion;
revoke execute on function lts_recognition_records.stage_reconciled_without_expansion(text,text,text,text,text) from lts_recognition_snapshot_custodian;
create function lts_recognition_records.stage_reconciled(scope_key text,policy_key text,audience text,payload text,comparisons text)
returns boolean language plpgsql security definer set search_path=pg_catalog,lts_recognition_records as $$
declare published lts_recognition_delta.cuts; items jsonb;
begin
 perform lts_automated_points.require_shadow();
 if payload is null or octet_length(payload)>4000000 then raise exception 'invalid expansion record scope'; end if;
 items:=payload::jsonb;
 if jsonb_typeof(items) is distinct from 'array' or jsonb_array_length(items)>2000 then raise exception 'invalid record batch'; end if;
 if exists(select from jsonb_array_elements(items) candidate where is_expansion(candidate)) then
    select c.* into published from lts_recognition_delta.visible_cut(scope_key,1) p join lts_recognition_delta.cuts c using(generation)
      where c.scope_digest=scope_key and c.policy_digest=policy_key;
    if not found or exists(select from jsonb_array_elements(items) candidate where is_expansion(candidate)
       and not expansion_record_in_cut(candidate,published)) then raise exception 'expansion record is outside the exact reconciled cut'; end if;
 end if;
 return stage_reconciled_without_expansion(scope_key,policy_key,audience,payload,comparisons);
end $$;
create or replace function lts_recognition_records.stage(scope_key text,policy_key text,audience text,payload text)
returns boolean language sql security definer set search_path=pg_catalog,lts_recognition_records as $$
 select stage_reconciled(scope_key,policy_key,audience,payload,'{}')
$$;
alter function lts_recognition_records.read_page(text,bigint,text,text,integer,text,text,bigint,bigint,text) rename to read_page_without_expansion;
revoke execute on function lts_recognition_records.read_page_without_expansion(text,bigint,text,text,integer,text,text,bigint,bigint,text) from lts_recognition_snapshot_reader;
create function lts_recognition_records.read_page(expected_scope text,minimum_epoch bigint,requested_view text,selector text,page_size integer,
 query_text text,requested_status text,cursor_epoch bigint,cursor_generation bigint,after_id text)
returns jsonb language plpgsql stable security definer set search_path=pg_catalog,lts_recognition_records as $$
declare reply jsonb; published lts_recognition_delta.cuts; policy_list jsonb;
begin
 reply:=read_page_without_expansion(expected_scope,minimum_epoch,requested_view,selector,page_size,query_text,requested_status,cursor_epoch,cursor_generation,after_id);
 if reply->>'status' is distinct from 'available' then return reply; end if;
 select c.* into published from lts_recognition_delta.cuts c where c.generation=(reply->>'generation')::bigint
   and c.epoch=(reply->>'epoch')::bigint and c.scope_digest=expected_scope;
 if not found or exists(select from jsonb_array_elements(reply->'records') candidate where is_expansion(candidate)
   and not expansion_record_in_cut(candidate,published)) then return '{"status":"unavailable"}'; end if;
 select jsonb_agg(jsonb_build_object('revision',policy.policy_wire::jsonb->>'revision','digest',policy.digest) order by policy.digest collate "C")
 into policy_list from lts_recognition_delta.publication_policy_sets seal
 cross join lateral unnest(seal.policy_digests) allowed(digest)
 join lts_automated_points.expansion_policies policy on policy.digest=allowed.digest
 where seal.epoch=published.epoch and seal.scope_digest=published.scope_digest and seal.anchor_digest=published.policy_digest
    and seal.digest=published.policy_set_digest;
 return case when policy_list is null then reply else reply||jsonb_build_object('expansionPolicies',policy_list) end;
end $$;
revoke all on function lts_recognition_records.is_expansion(jsonb),
 lts_recognition_records.expansion_record_in_cut(jsonb,lts_recognition_delta.cuts),
 lts_recognition_records.stage_reconciled(text,text,text,text,text),
 lts_recognition_records.read_page(text,bigint,text,text,integer,text,text,bigint,bigint,text) from public;
grant execute on function lts_recognition_records.stage_reconciled(text,text,text,text,text) to lts_recognition_snapshot_custodian;
grant execute on function lts_recognition_records.read_page(text,bigint,text,text,integer,text,text,bigint,bigint,text) to lts_recognition_snapshot_reader;
commit;
