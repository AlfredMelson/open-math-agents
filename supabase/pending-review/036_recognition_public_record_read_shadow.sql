-- Indexed public-record projection. This proposal can be adopted independently of
-- issuance only after a production source and publication authority are qualified.
begin;
select lts_automated_points.require_shadow();

create schema lts_recognition_records;
revoke all on schema lts_recognition_records from public;
create table lts_recognition_records.scopes (
    scope text primary key,
    policy text not null,
    manifest text not null
);
create table lts_recognition_records.records (
    scope text not null references lts_recognition_records.scopes,
    id text collate "C" not null,
    target text not null,
    status text not null,
    record jsonb not null,
    search tsvector generated always as (to_tsvector('simple'::regconfig,
        coalesce(record ->> 'title', '') || ' ' || coalesce(record ->> 'summary', ''))) stored,
    primary key (scope, id)
);
create index on lts_recognition_records.records (scope, target, id);
create index on lts_recognition_records.records (scope, status, id);
create index on lts_recognition_records.records using gin (search);
create table lts_recognition_records.contributors (
    scope text not null,
    handle text not null,
    work text collate "C" not null,
    primary key (scope, handle, work),
    foreign key (scope, work) references lts_recognition_records.records
);

-- Only the scope custodian can stage a reviewed projection. The same bytes must
-- already be bound to the 034 scope before a reader can expose them.
create function lts_recognition_records.stage(scope_key text, policy_key text, audience text, payload text)
returns boolean language plpgsql security definer
set search_path = pg_catalog, lts_recognition_records as $$
declare manifest_key text; items jsonb; allowed jsonb; candidate jsonb; valuation jsonb; inserted integer;
begin
    perform lts_automated_points.require_shadow();
    if policy_key is null or policy_key !~ '^[0-9a-f]{64}$'
        or audience is null or octet_length(audience) > 16000
        or payload is null or octet_length(payload) > 4000000 then
        raise exception 'invalid record scope';
    end if;
    manifest_key := encode(sha256(convert_to(payload, 'UTF8')), 'hex');
    if scope_key is distinct from encode(sha256(convert_to(
        'local-shadow-publication:' || manifest_key || ':' || policy_key || ':' || audience, 'UTF8')), 'hex') then
        raise exception 'record payload is not bound to the shadow publication scope';
    end if;
    items := payload::jsonb;
    allowed := audience::jsonb;
    if jsonb_typeof(allowed) <> 'array' or jsonb_typeof(items) <> 'array' or jsonb_array_length(items) > 2000 then
        raise exception 'invalid record batch';
    end if;

    insert into scopes values (scope_key, policy_key, manifest_key) on conflict do nothing;
    get diagnostics inserted = row_count;
    if inserted = 0 then return false; end if;
    for candidate in select value from jsonb_array_elements(items) loop
        if jsonb_typeof(candidate) is distinct from 'object'
           or candidate - array['id','targetId','title','summary','category','capturedAt','status','provenance',
                'contributors','evidence','valuation','accounting','earned'] <> '{}'::jsonb
           or lts_automated_points.valid_id(candidate->>'id') is not true
           or candidate->>'targetId' is null or length(candidate->>'targetId') > 200
           or candidate->>'status' is null or candidate->>'status' not in
                ('recorded','pending','recognized','held','equivalent','corrected','superseded')
           or candidate->'earned' is distinct from 'false'::jsonb
           or jsonb_typeof(candidate->'contributors') is distinct from 'array'
           or jsonb_array_length(candidate->'contributors') > 50
           or candidate->>'provenance' not in ('retained','synthetic')
           or candidate->>'provenance' is null then
            raise exception 'invalid public record';
        end if;
        if exists (select from jsonb_array_elements(candidate->'contributors') as x(person)
            where not (allowed ? (person->>'id')) or person->>'id' is null
                or person - array['id','handle','role'] <> '{}'::jsonb)
           or jsonb_typeof(candidate->'evidence') is distinct from 'array' then
            raise exception 'record crosses its approved audience';
        end if;
        if exists (select from jsonb_array_elements(candidate->'evidence') as x(item)
            where item - array['id','label','summary','url'] <> '{}'::jsonb) then
            raise exception 'unapproved evidence fields';
        end if;
        valuation := candidate->'valuation';
        if valuation is null or (valuation <> 'null'::jsonb and (
            valuation - array['amountMinor','band','policyRevision','policyDigest','evidenceDigest','resultDigest',
                'ruleId','allocations','explanation'] <> '{}'::jsonb or not exists (
            select from lts_automated_points.valuations v
            where v.digest = valuation->>'resultDigest' and v.work_id = candidate->>'id'
              and v.facts->'policyDigest' = valuation->'policyDigest'
              and v.facts->'policyRevision' = valuation->'policyRevision'
              and v.facts->'ruleId' = valuation->'ruleId'
              and v.facts->'evidenceDigest' = valuation->'evidenceDigest'
              and v.facts->'amountMinor' = valuation->'amountMinor'
              and v.facts->'band' = valuation->'band'
              and valuation->'allocations' = (
                  select jsonb_agg(jsonb_build_object('contributorId', a->>'beneficiaryId', 'amountMinor', a->'minor') order by ord)
                  from jsonb_array_elements(v.facts->'allocations') with ordinality as x(a, ord)
              )
        ))) then
            raise exception 'record valuation does not match the journaled automated result';
        end if;
        insert into records (scope,id,target,status,record)
          values (scope_key,candidate->>'id',candidate->>'targetId',candidate->>'status',candidate);
        insert into contributors
          select distinct scope_key, person->>'handle', candidate->>'id'
          from jsonb_array_elements(candidate->'contributors') person
          where (person->>'handle') collate "C" ~ '^[a-z0-9][a-z0-9-]{0,38}$';
    end loop;
    return true;
end $$;

create function lts_recognition_records.read_page(expected_scope text, minimum_epoch bigint,
    requested_view text, selector text, page_size integer, query_text text, requested_status text,
    cursor_epoch bigint, cursor_generation bigint, after_id text)
returns jsonb language plpgsql stable security definer
set search_path = pg_catalog, lts_recognition_records as $$
declare cut lts_recognition_delta.pointer; items jsonb; next_id text; published_policy text;
begin
    perform lts_automated_points.require_shadow();
    if requested_view not in ('list','work','target','contributor') or requested_view is null
       or (requested_view = 'list') <> (selector is null)
       or length(coalesce(selector,'')) > 200
       or page_size is null or page_size not between 1 and 20
       or (cursor_epoch is null) <> (cursor_generation is null)
       or (after_id is null) <> (cursor_epoch is null)
       or length(coalesce(query_text,'')) > 96 then
        raise exception 'invalid record query';
    end if;
    cut := lts_recognition_delta.visible_cut(expected_scope, minimum_epoch);
    if cut.generation is null then return '{"status":"unavailable"}'; end if;
    select c.policy_digest into published_policy from lts_recognition_delta.cuts c where c.generation = cut.generation;
    if not exists (select from scopes s where s.scope = expected_scope and s.policy = published_policy) then
        return '{"status":"unavailable"}';
    end if;
    if cursor_epoch is not null and (cursor_epoch,cursor_generation) <> (cut.epoch,cut.generation) then
        return '{"status":"stale_cursor"}';
    end if;
    with page as materialized (
        select r.id,r.record from records r
        where r.scope = expected_scope and r.id > coalesce(after_id, '') collate "C"
          and (requested_view = 'list'
            or (requested_view = 'work' and r.id = selector)
            or (requested_view = 'target' and r.target = selector)
            or (requested_view = 'contributor' and exists (
                select from contributors c where c.scope = r.scope and c.work = r.id and c.handle = selector
            )))
          and (requested_status is null or r.status = requested_status)
          and (query_text is null or r.search @@ websearch_to_tsquery('simple'::regconfig, query_text))
        order by r.id limit page_size + 1
    )
    select coalesce((select jsonb_agg(record order by id) from (select * from page order by id limit page_size) p), '[]'::jsonb),
           case when (select count(*) from page) > page_size
                then (select id from page order by id offset page_size - 1 limit 1) end
    into items, next_id;
    if requested_view = 'work' and jsonb_array_length(items) = 0 then return '{"status":"missing"}'; end if;
    return jsonb_build_object('status','available','epoch',cut.epoch,'generation',cut.generation,
        'digest',expected_scope,'expiresAt',to_char(cut.valid_until at time zone 'UTC','YYYY-MM-DD"T"HH24:MI:SS"Z"'),
        'records',items,'nextId',next_id);
end $$;

revoke all on all functions in schema lts_recognition_records from public;
grant usage on schema lts_recognition_records to lts_recognition_snapshot_custodian, lts_recognition_snapshot_reader;
grant execute on function lts_recognition_records.stage(text,text,text,text) to lts_recognition_snapshot_custodian;
grant execute on function lts_recognition_records.read_page(text,bigint,text,text,integer,text,text,bigint,bigint,text)
  to lts_recognition_snapshot_reader;
commit;
