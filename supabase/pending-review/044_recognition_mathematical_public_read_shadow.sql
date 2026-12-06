-- Private native projection. Mathematical records are visible only in an exact, certified journal cut.
begin;
select lts_automated_points.require_shadow();

create table lts_recognition_records.mathematical_comparisons (
    scope text not null,
    work text collate "C" not null,
    comparison_wire text not null check (octet_length(comparison_wire) <= 20000),
    primary key (scope, work),
    foreign key (scope, work) references lts_recognition_records.records (scope, id)
);

create function lts_recognition_records.is_mathematical(record jsonb)
returns boolean language sql immutable set search_path = pg_catalog as $$
    select coalesce(record->>'id' like 'mathematical:%'
        or record->'valuation'->>'ruleId' = 'mathematical-verified-units-v1', false)
$$;

create function lts_recognition_records.mathematical_record_in_cut(candidate jsonb, published lts_recognition_delta.cuts,
    comparison_wire text)
returns boolean language sql stable security definer set search_path = pg_catalog as $$
    select exists (
        select from lts_recognition_delta.publication_policy_sets seal
        join lts_automated_points.valuations value on value.digest = candidate->'valuation'->>'resultDigest'
        join lts_automated_points.mathematical_policies policy on policy.digest = value.facts->>'policyDigest'
        join lts_automated_points.movements movement on movement.valuation_digest = value.digest
        join lts_recognition_delta.events event on (event.movement_sequence, event.movement_digest) =
            (movement.sequence, movement.digest)
        join lts_automated_points.authorizations grant_row on grant_row.id = movement.authorization_id
        join lts_automated_points.mathematical_bindings binding on (binding.valuation_digest, binding.accounting_digest) =
            (value.digest, grant_row.evidence_digest)
        join lts_automated_points.mathematical_cut_entries entry on (entry.cut_digest, entry.decision_digest) =
            (binding.cut_digest, binding.decision_digest)
        cross join lateral (select (entry.entry->>'decision')::jsonb, comparison_wire::jsonb) as proof(decision, comparison)
        where seal.epoch = published.epoch and seal.scope_digest = published.scope_digest
          and seal.anchor_digest = published.policy_digest and seal.digest = published.policy_set_digest
          and policy.digest = any(seal.policy_digests)
          and value.work_id = candidate->>'id' and value.purpose_id = 'mathematical:verified-impact'
          and event.revision <= published.through_revision
          and proof.decision->>'targetId' = candidate->>'targetId'
          and proof.decision->>'comparisonDigest' = encode(sha256(convert_to(comparison_wire, 'UTF8')), 'hex')
          and jsonb_typeof(proof.comparison) = 'array'
          and proof.comparison->>1 = proof.decision->>'scopeDigest'
          and proof.comparison->>2 = proof.decision->>'route'
          and candidate->'category'->>'title' = case proof.comparison->>3
              when 'proves-exact-claim' then 'Complete proof'
              when 'refutes-exact-claim' then 'Complete disproof'
              when 'establishes-proper-subscope' then 'Partial result'
              when 'discharges-verified-obligations' then 'Reusable lemma'
              when 'independently-discharge-by-verified-transfer' then 'Research transfer' end
          and candidate->'category'->>'id' = case proof.decision->>'route'
              when 'complete-proof' then 'A01' when 'partial-result' then 'A03'
              when 'reusable-lemma' then 'A04' when 'research-transfer' then 'C07' end
          and candidate->>'provenance' = 'synthetic' and candidate->'earned' = 'false'::jsonb
          and ((movement.previous_movement_digest is null and candidate->>'status' = 'recognized'
                and candidate->>'accounting' = 'disabled')
            or (movement.previous_movement_digest is not null and candidate->>'status' = 'corrected'
                and candidate->>'accounting' = 'corrected'))
          and (candidate->'valuation') - 'explanation'::text = jsonb_build_object(
              'amountMinor', value.facts->'amountMinor', 'band', value.facts->'band',
              'policyRevision', value.facts->'policyRevision', 'policyDigest', value.facts->'policyDigest',
              'evidenceDigest', value.facts->'evidenceDigest', 'resultDigest', value.digest,
              'ruleId', value.facts->'ruleId', 'allocations',
              (select jsonb_agg(jsonb_build_object('contributorId', a->>'beneficiaryId', 'amountMinor', a->'minor') order by ord)
               from jsonb_array_elements(value.facts->'allocations') with ordinality as x(a, ord)))
          and (select jsonb_agg(person->>'id' order by (person->>'id') collate "C")
               from jsonb_array_elements(candidate->'contributors') as x(person)) = entry.entry->'beneficiaries'
          and not exists (
              select from lts_automated_points.movements newer
              join lts_recognition_delta.events included on (included.movement_sequence, included.movement_digest) =
                  (newer.sequence, newer.digest)
              where (newer.work_id, newer.purpose_id) = (value.work_id, value.purpose_id)
                and newer.sequence > movement.sequence and included.revision <= published.through_revision
          )
    )
$$;

alter function lts_recognition_records.stage(text,text,text,text) rename to stage_exact_v1;
revoke execute on function lts_recognition_records.stage_exact_v1(text,text,text,text) from lts_recognition_snapshot_custodian;
create function lts_recognition_records.stage_reconciled(scope_key text, policy_key text, audience text, payload text,
    comparisons text)
returns boolean language plpgsql security definer set search_path = pg_catalog, lts_recognition_records as $$
declare published lts_recognition_delta.cuts; items jsonb; witnesses jsonb; mathematical_count integer;
begin
    perform lts_automated_points.require_shadow();
    if payload is null or octet_length(payload) > 4000000
        or comparisons is null or octet_length(comparisons) > 500000 then raise exception 'invalid record scope'; end if;
    items := payload::jsonb;
    witnesses := comparisons::jsonb;
    if jsonb_typeof(items) <> 'array' or jsonb_array_length(items) > 2000
        or jsonb_typeof(witnesses) <> 'object' then raise exception 'invalid record batch'; end if;
    select count(*) into mathematical_count from jsonb_array_elements(items) candidate where is_mathematical(candidate);
    if mathematical_count <> (select count(*) from jsonb_object_keys(witnesses)) or exists (
        select from jsonb_each(witnesses) pair where jsonb_typeof(pair.value) <> 'string'
            or octet_length(pair.value #>> '{}') > 20000
    ) then raise exception 'invalid mathematical comparison witness batch'; end if;
    if mathematical_count > 0 then
        select c.* into published
        from lts_recognition_delta.visible_cut(scope_key, 1) p join lts_recognition_delta.cuts c using (generation)
        where c.scope_digest = scope_key and c.policy_digest = policy_key;
        if not found or exists (select from jsonb_array_elements(items) candidate
            where is_mathematical(candidate)
                and not mathematical_record_in_cut(candidate, published, witnesses->>(candidate->>'id'))) then
            raise exception 'mathematical record is outside the exact reconciled cut';
        end if;
    end if;
    if not stage_exact_v1(scope_key, policy_key, audience, payload) then return false; end if;
    insert into mathematical_comparisons(scope, work, comparison_wire)
        select scope_key, key, value from jsonb_each_text(witnesses);
    return true;
end $$;

create function lts_recognition_records.stage(scope_key text, policy_key text, audience text, payload text)
returns boolean language sql security definer set search_path = pg_catalog, lts_recognition_records as $$
    select stage_reconciled(scope_key, policy_key, audience, payload, '{}')
$$;

alter function lts_recognition_records.read_page(text,bigint,text,text,integer,text,text,bigint,bigint,text) rename to read_page_exact_v1;
revoke execute on function lts_recognition_records.read_page_exact_v1(text,bigint,text,text,integer,text,text,bigint,bigint,text)
  from lts_recognition_snapshot_reader;
create function lts_recognition_records.read_page(expected_scope text, minimum_epoch bigint,
    requested_view text, selector text, page_size integer, query_text text, requested_status text,
    cursor_epoch bigint, cursor_generation bigint, after_id text)
returns jsonb language plpgsql stable security definer set search_path = pg_catalog, lts_recognition_records as $$
declare reply jsonb; published lts_recognition_delta.cuts; policy_list jsonb;
begin
    reply := read_page_exact_v1(expected_scope, minimum_epoch, requested_view, selector, page_size,
        query_text, requested_status, cursor_epoch, cursor_generation, after_id);
    if reply->>'status' <> 'available' then return reply; end if;
    select c.* into published
    from lts_recognition_delta.cuts c
    where c.generation = (reply->>'generation')::bigint and c.epoch = (reply->>'epoch')::bigint
      and c.scope_digest = expected_scope;
    -- The page contains no more than 20 indexed records. A later correction
    -- makes stale mathematical record bytes unavailable in that newer cut.
    if exists (select from jsonb_array_elements(reply->'records') candidate
        left join mathematical_comparisons comparison
            on (comparison.scope, comparison.work) = (expected_scope, candidate->>'id')
        where is_mathematical(candidate)
            and not mathematical_record_in_cut(candidate, published, comparison.comparison_wire)) then
        return '{"status":"unavailable"}';
    end if;
    select jsonb_agg(jsonb_build_object('revision', policy.contract_wire::jsonb->>'revision', 'digest', policy.digest)
                     order by policy.digest collate "C") into policy_list
    from lts_recognition_delta.publication_policy_sets seal
    cross join lateral unnest(seal.policy_digests) as allowed(digest)
    join lts_automated_points.mathematical_policies policy on policy.digest = allowed.digest
    where seal.epoch = published.epoch and seal.scope_digest = published.scope_digest
      and seal.anchor_digest = published.policy_digest and seal.digest = published.policy_set_digest;
    return case when policy_list is null then reply
                else reply || jsonb_build_object('mathematicalPolicies', policy_list) end;
end $$;

revoke all on function lts_recognition_records.is_mathematical(jsonb),
    lts_recognition_records.mathematical_record_in_cut(jsonb, lts_recognition_delta.cuts,text),
    lts_recognition_records.stage(text,text,text,text),
    lts_recognition_records.stage_reconciled(text,text,text,text,text),
    lts_recognition_records.read_page(text,bigint,text,text,integer,text,text,bigint,bigint,text) from public;
grant execute on function lts_recognition_records.stage(text,text,text,text),
    lts_recognition_records.stage_reconciled(text,text,text,text,text) to lts_recognition_snapshot_custodian;
grant execute on function lts_recognition_records.read_page(text,bigint,text,text,integer,text,text,bigint,bigint,text)
  to lts_recognition_snapshot_reader;
commit;
