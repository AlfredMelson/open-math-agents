-- Optional after 047/048 and 051. Exact marginal valuations only; no new
-- public earned balance, no new scorer, no generic numeric band bypass.
begin;
select lts_automated_points.require_shadow();
alter table lts_automated_points.policies drop constraint policies_rule_id_check;
alter table lts_automated_points.policies add constraint policies_rule_id_check check (
 rule_id in ('E02-matched-cpu-v1','mathematical-verified-units-v1','e01-marginal-cumulative-v1') or
 (rule_id ~ '^expansion-[a-f][0-9]{2}-v1$' and lts_automated_points.expansion_engine(upper(substring(rule_id from 11 for 3))) is not null));
-- Register the sealed ordinary cumulative schedule for policy-set membership.
-- These are NOT individual marginal rates; 049 and independent replay compute
-- the actual marginal difference, which can fall outside these denominations.
create function lts_automated_points.register_marginal_publication_policy(expected_cut text) returns text
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare marginal_doc jsonb; policy_digest text;
begin
 perform require_mathematical_custody();
 select c.wire::jsonb into strict marginal_doc from marginal_cuts c where c.digest=expected_cut;
 perform expansion_assert(math_hash((select c.wire from marginal_cuts c where c.digest=expected_cut))=expected_cut,'marginal publication custody changed');
 policy_digest:=expansion_fact_digest(marginal_doc->'policy','e01-marginal-policy');
 perform expansion_assert(marginal_doc->'policy'->'body'->>'mode'='synthetic-shadow-only' and marginal_doc->'earned'='false'::jsonb,'invalid marginal publication policy');
 insert into policies select 'lts-e01-marginal-shadow','fixture-e01-marginal-v1',policy_digest,'e01-marginal-cumulative-v1',rates.band,rates.minor
 from (values ('limited',50),('substantive',300),('material',1000),('major',2000)) rates(band,minor) on conflict do nothing;
 return policy_digest;
end $$;
create function lts_recognition_records.is_marginal(candidate jsonb) returns boolean
language sql immutable set search_path=pg_catalog as $$
 select coalesce(candidate->>'id' like 'e01m:%' or candidate->'valuation'->>'ruleId'='e01-marginal-cumulative-v1' or candidate->'valuation'->>'band'='marginal',false)
$$;
create function lts_recognition_records.marginal_record_in_cut(candidate jsonb,published lts_recognition_delta.cuts) returns boolean
language sql stable security definer set search_path=pg_catalog as $$
 select coalesce(candidate->>'provenance'='synthetic' and candidate->'earned'='false'::jsonb
  and candidate->>'id' ~ '^e01m:[a-f0-9]{64}$' and candidate->'category'->>'id'='E01'
  and candidate->'category'->>'title'='Meaningfully shorter proof' and candidate->>'status'='recognized' and candidate->>'accounting'='disabled'
  and exists(select from lts_automated_points.unified_state s join lts_automated_points.unified_cuts c on c.digest=s.active_cut
   join lts_automated_points.expansion_state x on x.active_cut=c.expansion_cut join lts_automated_points.overlap_priority_cuts p on p.unified_cut=c.digest
   where s.singleton and x.fenced)
  and exists(
   select from lts_recognition_delta.publication_policy_sets seal
   join lts_automated_points.valuations value on value.digest=candidate->'valuation'->>'resultDigest'
   join lts_automated_points.movements movement on movement.valuation_digest=value.digest
   join lts_recognition_delta.events event on (event.movement_sequence,event.movement_digest)=(movement.sequence,movement.digest)
   join lts_automated_points.authorizations grant_row on grant_row.id=movement.authorization_id
   join lts_automated_points.unified_authorizations auth on auth.authorization_id=grant_row.id
   join lts_automated_points.unified_entries unified on (unified.cut_digest,unified.valuation_digest)=(auth.cut_digest,auth.valuation_digest)
   join lts_automated_points.unified_cuts cut on cut.digest=unified.cut_digest
   join lts_automated_points.marginal_entries entry on (entry.valuation_digest,entry.accounting_digest)=(value.digest,grant_row.evidence_digest)
   join lts_automated_points.marginal_cuts mc on mc.digest=entry.cut_digest and mc.expansion_cut=cut.expansion_cut
   join lts_automated_points.unified_origins origin on origin.movement_digest=movement.digest and origin.valuation_digest=value.digest and origin.achievement_digest=unified.achievement_digest
   where seal.epoch=published.epoch and seal.scope_digest=published.scope_digest and seal.anchor_digest=published.policy_digest and seal.digest=published.policy_set_digest
    and (value.facts->>'policyDigest')=any(seal.policy_digests)
    and value.work_id=candidate->>'id' and value.purpose_id='e01:marginal-shortening-shadow'
    and value.facts->>'ruleId'='e01-marginal-cumulative-v1' and value.facts->>'band'='marginal'
    and value.facts->>'policyId'='lts-e01-marginal-shadow' and value.facts->>'policyRevision'='fixture-e01-marginal-v1'
    and entry.entry->'valuation'=value.facts and unified.entry->>'valuationDigest'=value.digest
    and entry.entry->'selection'->>'targetId'=candidate->>'targetId'
    and movement.previous_movement_digest is null and event.revision<=published.through_revision
    and (candidate->'valuation')-'explanation'::text=jsonb_build_object('amountMinor',value.facts->'amountMinor','band',value.facts->'band',
     'policyRevision',value.facts->'policyRevision','policyDigest',value.facts->'policyDigest','evidenceDigest',value.facts->'evidenceDigest',
     'resultDigest',value.digest,'ruleId',value.facts->'ruleId','allocations',(select jsonb_agg(jsonb_build_object('contributorId',a->>'beneficiaryId','amountMinor',a->'minor') order by ord) from jsonb_array_elements(value.facts->'allocations') with ordinality x(a,ord)))
    and (candidate->'valuation'->'explanation')=jsonb_build_array(
      jsonb_build_object('label','Normalized proof length','detail',(entry.entry->>'previousBestChars')||' to '||(entry.entry->>'bestChars')||' characters.'),
      jsonb_build_object('label','Marginal valuation','detail',(entry.entry->>'marginalMinor')||' minor units; cumulative value '||(entry.entry->>'cumulativeMinor')||' minor units.'),
      jsonb_build_object('label','Submission priority','detail','Authenticated synthetic admission ordinal '||(entry.entry->'selection'->>'admittedFrom')||'; checking order does not determine priority.'),
      jsonb_build_object('label','Point status','detail','Synthetic shadow movement. No award was issued.'))
    and (select jsonb_agg(person->>'id' order by (person->>'id') collate "C") from jsonb_array_elements(candidate->'contributors') x(person))
       =(select jsonb_agg(a->>'beneficiaryId' order by (a->>'beneficiaryId') collate "C") from jsonb_array_elements(value.facts->'allocations') x(a))
  ),false)
$$;
alter function lts_recognition_records.stage_reconciled(text,text,text,text,text) rename to stage_reconciled_without_marginal;
revoke execute on function lts_recognition_records.stage_reconciled_without_marginal(text,text,text,text,text) from lts_recognition_snapshot_custodian;
create function lts_recognition_records.stage_reconciled(scope_key text,policy_key text,audience text,payload text,comparisons text) returns boolean
language plpgsql security definer set search_path=pg_catalog,lts_recognition_records as $$
declare published_cut lts_recognition_delta.cuts; items jsonb;
begin
 perform lts_automated_points.require_shadow();
 if payload is null or octet_length(payload)>4000000 then raise exception 'invalid marginal record scope';end if;
 items:=payload::jsonb;
 if jsonb_typeof(items) is distinct from 'array' or jsonb_array_length(items)>2000 then raise exception 'invalid marginal record batch';end if;
 if exists(select from jsonb_array_elements(items) j(value) where is_marginal(j.value)) then
  select c.* into published_cut from lts_recognition_delta.visible_cut(scope_key,1) p join lts_recognition_delta.cuts c using(generation)
   where c.scope_digest=scope_key and c.policy_digest=policy_key;
  if not found or exists(select from jsonb_array_elements(items) j(value) where is_marginal(j.value) and not marginal_record_in_cut(j.value,published_cut)) then
    raise exception 'marginal record outside exact reconciled cut';end if;
 end if;
 return stage_reconciled_without_marginal(scope_key,policy_key,audience,payload,comparisons);
end $$;
create or replace function lts_recognition_records.stage(scope_key text,policy_key text,audience text,payload text) returns boolean
language sql security definer set search_path=pg_catalog,lts_recognition_records as $$select stage_reconciled(scope_key,policy_key,audience,payload,'{}')$$;
alter function lts_recognition_records.read_page(text,bigint,text,text,integer,text,text,bigint,bigint,text) rename to read_page_without_marginal;
revoke execute on function lts_recognition_records.read_page_without_marginal(text,bigint,text,text,integer,text,text,bigint,bigint,text) from lts_recognition_snapshot_reader;
create function lts_recognition_records.read_page(expected_scope text,minimum_epoch bigint,requested_view text,selector text,page_size integer,query_text text,requested_status text,cursor_epoch bigint,cursor_generation bigint,after_id text) returns jsonb
language plpgsql stable security definer set search_path=pg_catalog,lts_recognition_records as $$
declare reply jsonb; published_cut lts_recognition_delta.cuts; marginal_policies jsonb;
begin
 if not exists(select from lts_automated_points.unified_state s join lts_automated_points.unified_cuts c on c.digest=s.active_cut
  join lts_automated_points.expansion_state x on x.active_cut=c.expansion_cut join lts_automated_points.overlap_priority_cuts p on p.unified_cut=c.digest
  cross join lts_recognition_shadow_control.scope control where s.singleton and x.fenced and control.singleton and not control.paused)
  then return '{"status":"unavailable"}';end if;
 reply:=read_page_without_marginal(expected_scope,minimum_epoch,requested_view,selector,page_size,query_text,requested_status,cursor_epoch,cursor_generation,after_id);
 if reply->>'status' is distinct from 'available' then return reply;end if;
 select c.* into published_cut from lts_recognition_delta.cuts c where c.generation=(reply->>'generation')::bigint and c.epoch=(reply->>'epoch')::bigint and c.scope_digest=expected_scope;
 if not found or exists(select from jsonb_array_elements(reply->'records') j(value) where is_marginal(j.value) and not marginal_record_in_cut(j.value,published_cut)) then return '{"status":"unavailable"}';end if;
 select jsonb_agg(jsonb_build_object('revision',p.revision,'digest',p.digest) order by p.digest collate "C") into marginal_policies from (
  select distinct policy.revision,policy.digest from lts_recognition_delta.publication_policy_sets seal
  join lts_automated_points.policies policy on policy.digest=any(seal.policy_digests)
  where seal.epoch=published_cut.epoch and seal.scope_digest=published_cut.scope_digest and seal.digest=published_cut.policy_set_digest
   and policy.policy_id='lts-e01-marginal-shadow' and policy.rule_id='e01-marginal-cumulative-v1') p;
 return case when marginal_policies is null then reply else reply||jsonb_build_object('marginalPolicies',marginal_policies) end;
end $$;
revoke all on function lts_automated_points.register_marginal_publication_policy(text),lts_recognition_records.is_marginal(jsonb),
 lts_recognition_records.marginal_record_in_cut(jsonb,lts_recognition_delta.cuts),lts_recognition_records.stage_reconciled(text,text,text,text,text),
 lts_recognition_records.read_page(text,bigint,text,text,integer,text,text,bigint,bigint,text) from public;
grant execute on function lts_automated_points.register_marginal_publication_policy(text) to lts_recognition_shadow_custodian;
grant execute on function lts_recognition_records.stage_reconciled(text,text,text,text,text) to lts_recognition_snapshot_custodian;
grant execute on function lts_recognition_records.read_page(text,bigint,text,text,integer,text,text,bigint,bigint,text) to lts_recognition_snapshot_reader;
commit;
