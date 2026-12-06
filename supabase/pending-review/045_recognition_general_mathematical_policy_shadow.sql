-- Disposable shadow support for independently verified open mathematical outcomes.
begin;
select lts_automated_points.require_shadow();

create table lts_automated_points.general_mathematical_achievements (
    cut_digest text not null,
    decision_digest text not null,
    achievement_digest text not null,
    comparison_wire text not null,
    primary key (cut_digest, decision_digest),
    unique (cut_digest, achievement_digest),
    foreign key (cut_digest, decision_digest)
        references lts_automated_points.mathematical_cut_entries (cut_digest, decision_digest)
);

create table lts_automated_points.general_mathematical_origins (
    achievement_digest text primary key,
    work_id text not null unique,
    movement_digest text not null unique references lts_automated_points.movements (digest)
        deferrable initially deferred
);

create function lts_automated_points.check_general_registry_binding() returns trigger
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
begin
    -- Cross-registry equivalence does not follow from signatures or policy version.
    perform pg_advisory_xact_lock(270319, 0);
    if exists (
        select from mathematical_policies p
        where ('lts.mathematical-valuation.v3' in (p.contract_wire::jsonb->>'schema', new.contract_wire::jsonb->>'schema'))
          and (p.contract_wire::jsonb->>'schema', p.contract_wire::jsonb->>'domainDigest')
              is distinct from (new.contract_wire::jsonb->>'schema', new.contract_wire::jsonb->>'domainDigest')
    ) then raise exception 'general mathematics requires one independently sealed registry'; end if;
    return new;
end $$;

create trigger general_registry_binding before insert on lts_automated_points.mathematical_policies
    for each row execute function lts_automated_points.check_general_registry_binding();

create function lts_automated_points.register_general_mathematical_policy(contract_wire text, approval_digest text) returns text
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    approved mathematical_policies;
    policy jsonb;
    policy_digest text;
begin
    perform require_mathematical_custody();
    if contract_wire is null or octet_length(contract_wire) > 8192
       or not lts_recognition_snapshot.is_digest(approval_digest) then
        raise exception 'invalid independently approved general mathematical policy';
    end if;
    policy := contract_wire::jsonb;
    policy_digest := math_hash(contract_wire);
    if policy->>'schema' is distinct from 'lts.mathematical-valuation.v3'
       or coalesce(policy->>'revision' !~ '^[a-z0-9][a-z0-9.-]{0,100}$', true)
       or not lts_recognition_snapshot.is_digest(policy->>'domainDigest')
       or jsonb_typeof(policy->'rules') is distinct from 'array' then
        raise exception 'invalid general mathematical policy wire';
    end if;
    insert into mathematical_policies values (policy_digest, contract_wire, approval_digest) on conflict do nothing;
    select * into strict approved from mathematical_policies where digest = policy_digest;
    if (approved.contract_wire, approved.approval_digest) is distinct from (contract_wire, approval_digest) then
        raise exception 'general mathematical policy approval is immutable';
    end if;
    insert into policies
        select 'lts-mathematical-valuation', policy->>'revision', policy_digest, 'mathematical-verified-units-v1', band, minor
        from (values ('limited', 50), ('substantive', 300), ('material', 1000), ('major', 2000)) rates(band, minor)
        on conflict do nothing;
    return policy_digest;
end $$;

create function lts_automated_points.activate_general_mathematical_cut(
    wire text, expected_digest text, achievements_wire text, achievements_digest text
) returns bigint
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    coverage jsonb;
    pin jsonb;
    comparison jsonb;
    decision jsonb;
    stored general_mathematical_achievements;
    generation bigint;
    required integer;
begin
    perform require_shadow();
    if achievements_wire is null or octet_length(achievements_wire) > 1000000
       or achievements_digest is distinct from math_hash(achievements_wire) then
        raise exception 'achievement census bytes do not match the independently verified digest';
    end if;
    coverage := achievements_wire::jsonb;
    if coverage->>'schema' is distinct from 'lts.mathematical-achievement-cut.v1'
       or coverage->>'cutDigest' is distinct from expected_digest
       or jsonb_typeof(coverage->'entries') is distinct from 'array'
       or (select count(*) from json_object_keys(achievements_wire::json)) <> 3 then
        raise exception 'invalid general mathematical achievement census';
    end if;

    -- The base function pins the exact decision/identity/coverage cut and holds
    -- its writer lock through the additional independent comparison checks.
    generation := activate_mathematical_cut(wire, expected_digest);
    select count(*) into required from mathematical_cut_entries e
        join mathematical_policies p on p.digest = (e.entry->>'decision')::jsonb->>'policyDigest'
        where e.cut_digest = expected_digest and p.contract_wire::jsonb->>'schema' = 'lts.mathematical-valuation.v3';
    if required = 0 or jsonb_array_length(coverage->'entries') <> required then
        raise exception 'general mathematical achievement census is incomplete';
    end if;
    for pin in select value from jsonb_array_elements(coverage->'entries') loop
        if jsonb_typeof(pin) is distinct from 'array' or jsonb_array_length(pin) <> 3
           or not lts_recognition_snapshot.is_digest(pin->>0)
           or not lts_recognition_snapshot.is_digest(pin->>1)
           or jsonb_typeof(pin->2) is distinct from 'string' then
            raise exception 'invalid general mathematical achievement entry';
        end if;
        select (e.entry->>'decision')::jsonb into strict decision from mathematical_cut_entries e
            join mathematical_policies p on p.digest = (e.entry->>'decision')::jsonb->>'policyDigest'
            where (e.cut_digest, e.decision_digest) = (expected_digest, pin->>0)
                  and p.contract_wire::jsonb->>'schema' = 'lts.mathematical-valuation.v3';
        comparison := (pin->>2)::jsonb;
        if math_hash(pin->>2) is distinct from decision->>'comparisonDigest'
           or jsonb_typeof(comparison) is distinct from 'array' or jsonb_array_length(comparison) <> 7
           or comparison->>0 is distinct from 'lts.mathematical-normalized-comparison.v1'
           or comparison->>1 is distinct from decision->>'scopeDigest'
           or comparison->>2 is distinct from decision->>'route'
           or comparison->>6 is distinct from pin->>1
           or jsonb_typeof(comparison->4) is distinct from 'array'
           or jsonb_typeof(comparison->5) is distinct from 'array' then
            raise exception 'achievement does not bind the exact normalized mathematical comparison';
        end if;
        if jsonb_array_length(comparison->5) not between 1 and 64
           or not ((comparison->5) @> (comparison->4))
           or exists (select from jsonb_array_elements((comparison->4) || (comparison->5)) AS units(unit)
                      where jsonb_typeof(unit) <> 'string' or not lts_recognition_snapshot.is_digest(unit #>> '{}'))
           or (select count(distinct value) from jsonb_array_elements_text(comparison->5)
                 where not ((comparison->4) ? value)) <> (decision->>'impactUnits')::integer then
            raise exception 'achievement does not bind the verified additional units';
        end if;
        insert into general_mathematical_achievements values (expected_digest, pin->>0, pin->>1, pin->>2)
            on conflict (cut_digest, decision_digest) do nothing;
        select * into strict stored from general_mathematical_achievements
            where (cut_digest, decision_digest) = (expected_digest, pin->>0);
        if (stored.achievement_digest, stored.comparison_wire) is distinct from (pin->>1, pin->>2) then
            raise exception 'mathematical achievement custody is immutable';
        end if;
    end loop;
    if (select count(*) from general_mathematical_achievements where cut_digest = expected_digest) <> required then
        raise exception 'general mathematical achievement census is incomplete';
    end if;
    return generation;
end $$;

create function lts_automated_points.check_general_mathematical_movement() returns trigger
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    achievement text;
begin
    if not exists (
        select from valuations v join mathematical_policies p on p.digest = v.facts->>'policyDigest'
        where v.digest = new.valuation_digest and p.contract_wire::jsonb->>'schema' = 'lts.mathematical-valuation.v3'
    ) then return new; end if;
    select g.achievement_digest into achievement from authorizations a
        join mathematical_bindings b on (b.valuation_digest,b.accounting_digest) = (a.valuation_digest,a.evidence_digest)
        join general_mathematical_achievements g on (g.cut_digest,g.decision_digest) = (b.cut_digest,b.decision_digest)
        where a.id = new.authorization_id;
    if achievement is null then raise exception 'verified general mathematical achievement is required'; end if;
    if new.previous_movement_digest is null then
        insert into general_mathematical_origins values (achievement, new.work_id, new.digest)
            on conflict do nothing;
        if not found then raise exception 'verified mathematical achievement already has an original movement'; end if;
    elsif not exists (
        select from general_mathematical_origins o where o.achievement_digest = achievement and o.work_id = new.work_id
    ) then
        raise exception 'correction does not bind the original mathematical achievement';
    end if;
    return new;
end $$;

create trigger zzz_recognition_general_mathematical_movement before insert on lts_automated_points.movements
    for each row when (new.purpose_id = 'mathematical:verified-impact')
    execute function lts_automated_points.check_general_mathematical_movement();

alter function lts_automated_points.strict_journal_digest() rename to strict_journal_digest_without_general_math;
create function lts_automated_points.strict_journal_digest() returns jsonb
language plpgsql stable security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    status jsonb := strict_journal_digest_without_general_math();
    source regclass;
    rows_found bigint;
    table_digest text;
    pin jsonb := '{}'::jsonb;
begin
    foreach source in array array['general_mathematical_achievements','general_mathematical_origins']::regclass[] loop
        execute format($query$
            select count(*), math_hash(coalesce(string_agg(h, '' order by h collate "C"), ''))
            from (select math_hash(to_jsonb(row_data)::text) h from %s row_data limit 4097) bounded
        $query$, source) into rows_found, table_digest;
        if rows_found > 4096 then raise exception 'strict restore exceeds the audited general mathematics limit'; end if;
        if rows_found > 0 then pin := pin || jsonb_build_object(source::text, jsonb_build_array(rows_found, table_digest)); end if;
    end loop;
    if pin = '{}'::jsonb then return status; end if;
    return status || jsonb_build_object('journalDigest', math_hash((status->>'journalDigest') || ':' || pin::text));
end $$;

revoke all on function lts_automated_points.check_general_registry_binding(),
    lts_automated_points.register_general_mathematical_policy(text,text),
    lts_automated_points.activate_general_mathematical_cut(text,text,text,text),
    lts_automated_points.check_general_mathematical_movement(), lts_automated_points.strict_journal_digest() from public;
grant execute on function lts_automated_points.register_general_mathematical_policy(text,text),
    lts_automated_points.activate_general_mathematical_cut(text,text,text,text) to lts_recognition_shadow_custodian;
commit;
