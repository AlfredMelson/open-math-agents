-- Only the disposable strict writer uses these additional custody and identity checks.
begin;
select lts_automated_points.require_shadow();

lock table lts_automated_points.semantic_frontiers in access exclusive mode;
do $$
begin
    if exists (select from lts_automated_points.semantic_frontiers) then
        raise exception 'verified semantic edges require a fresh disposable frontier';
    end if;
end $$;

create table lts_automated_points.semantic_frontier_edges (
    frontier_digest text not null references lts_automated_points.semantic_frontiers (digest),
    transition_digest text not null,
    scope_digest text not null,
    primary key (frontier_digest, transition_digest, scope_digest),
    unique (frontier_digest, transition_digest)
);
alter table lts_automated_points.semantic_bindings
    add constraint semantic_binding_requires_verified_edge
    foreign key (frontier_digest, transition_digest, scope_digest)
    references lts_automated_points.semantic_frontier_edges (frontier_digest, transition_digest, scope_digest);

create function lts_automated_points.activate_verified_semantic_frontier(frontier text, policy text, wire text)
returns bigint
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    envelope jsonb;
    body jsonb;
    releases text[];
    scopes text[];
    active_generation bigint;
begin
    perform require_shadow();
    if wire is null or octet_length(wire) > 98304
       or encode(sha256(convert_to(wire, 'UTF8')), 'hex') is distinct from frontier then
        raise exception 'frontier wire does not match the independently verified digest';
    end if;
    envelope := wire::jsonb;
    body := envelope->2;
    if jsonb_typeof(envelope) is distinct from 'array' or envelope->>0 is distinct from 'lts.e02-release-frontier.v1'
       or coalesce(valid_id(envelope->>1), false) is false or jsonb_typeof(body) is distinct from 'object' then
        raise exception 'invalid E02 frontier wire';
    end if;
    if jsonb_array_length(envelope) <> 3
       or (select count(*) from jsonb_object_keys(body)) <> 8
       or coalesce(body->>'cutDigest' ~ '^[0-9a-f]{64}$', false) is false
       or coalesce(body->>'targetId' ~ '^[A-Za-z0-9_][A-Za-z0-9_.:''-]{0,159}$', false) is false
       or body->>'purposeId' is distinct from 'e02:checking-efficiency'
       or exists (select from unnest(array['cutDigest', 'targetId', 'workloadSha256',
                                                  'toolchainSha256', 'protocolSha256']) key
                  where jsonb_typeof(body->key) is distinct from 'string')
       or jsonb_typeof(body->'releases') is distinct from 'array'
       or jsonb_typeof(body->'accountingScopes') is distinct from 'array' then
        raise exception 'invalid E02 frontier body';
    end if;
    if jsonb_array_length(body->'releases') not between 2 and 513
       or jsonb_array_length(body->'accountingScopes') <> jsonb_array_length(body->'releases') - 1
       or exists (select from jsonb_array_elements(body->'releases') h
                  where jsonb_typeof(h) <> 'string' or h #>> '{}' !~ '^[0-9a-f]{64}$')
       or exists (select from jsonb_array_elements(body->'accountingScopes') h
                  where jsonb_typeof(h) <> 'string' or h #>> '{}' !~ '^[0-9a-f]{64}$') then
        raise exception 'invalid E02 frontier release sequence or accounting scopes';
    end if;
    releases := array(select value from jsonb_array_elements_text(body->'releases') with ordinality
                      order by ordinality);
    scopes := array(select value from jsonb_array_elements_text(body->'accountingScopes') with ordinality
                    order by ordinality);
    if (select count(distinct h) from unnest(releases) h) <> cardinality(releases) then
        raise exception 'E02 frontier release sequence repeats an artifact';
    end if;
    active_generation := activate_semantic_frontier(frontier, policy, body->>'workloadSha256',
                                                  body->>'toolchainSha256', body->>'protocolSha256');
    insert into semantic_frontier_edges
    select frontier, encode(sha256(convert_to('lts.e02-artifact-transition.v1' || chr(10) ||
           releases[position] || chr(10) || releases[position + 1], 'UTF8')), 'hex'), scopes[position]
    from generate_subscripts(scopes, 1) position on conflict do nothing;
    return active_generation;
end $$;

create function lts_automated_points.check_canonical_semantic_beneficiaries() returns trigger
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
begin
    if exists (
        select from valuations v
        cross join lateral jsonb_array_elements(v.facts->'allocations') item
        cross join lateral (select item->>'beneficiaryId' as id) beneficiary
        where v.digest = new.valuation_digest and (
            id !~ '^github:[1-9][0-9]{0,19}$' or
            (length(id) = 27 and id collate "C" > 'github:18446744073709551615' collate "C"))
    ) then
        raise exception 'verified semantic beneficiaries require canonical GitHub account IDs';
    end if;
    return new;
end $$;

create trigger canonical_semantic_beneficiaries before insert on lts_automated_points.semantic_bindings
    for each row execute function lts_automated_points.check_canonical_semantic_beneficiaries();

revoke execute on function lts_automated_points.activate_semantic_frontier(text, text, text, text, text)
    from lts_recognition_shadow_custodian;
revoke all on function lts_automated_points.activate_verified_semantic_frontier(text, text, text),
    lts_automated_points.check_canonical_semantic_beneficiaries() from public;
grant execute on function lts_automated_points.activate_verified_semantic_frontier(text, text, text)
    to lts_recognition_shadow_custodian;
commit;
