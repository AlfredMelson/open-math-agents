-- Strict disposable E02 accounting only. Earlier shadow qualifications use their frozen migrations.
begin;
select lts_automated_points.require_shadow();

-- Older fixture movements lack independently verified origins and must never be adopted implicitly.
lock table lts_automated_points.movements, lts_automated_points.authorizations in access exclusive mode;
do $$
begin
    if exists (select from lts_automated_points.movements) or exists (select from lts_automated_points.authorizations) then
        raise exception 'strict semantic qualification requires a fresh disposable journal';
    end if;
end $$;

create role lts_automated_points_semantic nologin;
create table lts_automated_points.semantic_frontiers (
    generation bigint generated always as identity primary key,
    digest text not null unique check (digest ~ '^[0-9a-f]{64}$'),
    policy_digest text not null check (policy_digest ~ '^[0-9a-f]{64}$'),
    workload_digest text not null check (workload_digest ~ '^[0-9a-f]{64}$'),
    toolchain_digest text not null check (toolchain_digest ~ '^[0-9a-f]{64}$'),
    protocol_digest text not null check (protocol_digest ~ '^[0-9a-f]{64}$')
);
create table lts_automated_points.semantic_bindings (
    valuation_digest text not null references lts_automated_points.valuations (digest),
    accounting_digest text not null,
    frontier_digest text not null references lts_automated_points.semantic_frontiers (digest),
    scope_digest text not null,
    work_id text not null,
    transition_digest text not null check (transition_digest ~ '^[0-9a-f]{64}$'),
    comparison text[] not null,
    source_digest text not null,
    identity_digest text not null,
    accounting_issuer text not null,
    primary key (valuation_digest, accounting_digest)
);
create table lts_automated_points.semantic_origins (
    transition_digest text primary key check (transition_digest ~ '^[0-9a-f]{64}$'),
    work_id text not null,
    movement_digest text not null unique references lts_automated_points.movements (digest) deferrable initially deferred
);

create function lts_automated_points.activate_semantic_frontier(
    frontier text, policy text, workload text, toolchain text, protocol text
) returns bigint
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare current_frontier semantic_frontiers; next_generation bigint;
begin
    perform require_shadow();
    if exists (select from unnest(array[frontier, workload, toolchain, protocol]) h where h is null or h !~ '^[0-9a-f]{64}$')
       or not exists (select from policies p where p.digest = policy) then
        raise exception 'unrecognized semantic frontier, policy or comparison context';
    end if;
    perform pg_advisory_xact_lock(270311, 0);
    select * into current_frontier from semantic_frontiers order by generation desc limit 1;
    if current_frontier.digest = frontier then
        if (current_frontier.policy_digest, current_frontier.workload_digest, current_frontier.toolchain_digest,
            current_frontier.protocol_digest) is distinct from (policy, workload, toolchain, protocol) then
            raise exception 'active semantic frontier cannot change its pinned policy or comparison context';
        end if;
        return current_frontier.generation;
    end if;
    if exists (select from semantic_frontiers f where f.digest = frontier) then
        raise exception 'a retired semantic frontier cannot become active again';
    end if;
    insert into semantic_frontiers (digest, policy_digest, workload_digest, toolchain_digest, protocol_digest)
        values (frontier, policy, workload, toolchain, protocol) returning generation into next_generation;
    return next_generation;
end $$;

create function lts_automated_points.bind_semantic_effect(
    result_digest text, baseline text, candidate text, workload text, toolchain text, protocol text,
    source_fact text, identity_fact text, accounting_fact text, accounting_scope text, accounting_issuer text,
    review_frontier text
) returns jsonb
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    valuation valuations;
    frontier semantic_frontiers;
    comparison text[] := array[baseline, candidate, workload, toolchain, protocol];
    canonical_work text;
    artifact_transition text;
    evidence text;
    policy text;
    expected_accounting text;
    old semantic_bindings;
begin
    perform require_shadow();
    if exists (select from unnest(comparison || array[result_digest, source_fact, identity_fact,
        accounting_fact, accounting_scope, review_frontier]) h where h is null or h !~ '^[0-9a-f]{64}$')
        or baseline = candidate or valid_id(accounting_issuer) is not true then
        raise exception 'invalid semantic receipt binding';
    end if;
    perform pg_advisory_xact_lock(270304, hashtext(result_digest));
    perform pg_advisory_xact_lock_shared(270311, 0);
    select * into frontier from semantic_frontiers order by generation desc limit 1;
    if frontier.digest is distinct from review_frontier then
        raise exception 'semantic binding requires the active custody frontier';
    end if;
    if (frontier.workload_digest, frontier.toolchain_digest, frontier.protocol_digest) is distinct from (workload, toolchain, protocol) then
        raise exception 'semantic binding differs from the active frontier comparison context';
    end if;
    select * into valuation from valuations v where v.digest = result_digest;
    canonical_work := 'e02:' || encode(sha256(convert_to('lts.e02-effect.v1' || chr(10) ||
        array_to_string(comparison, chr(10)), 'UTF8')), 'hex');
    if (valuation.work_id, valuation.purpose_id) is distinct from (canonical_work, 'e02:checking-efficiency') then
        raise exception 'valuation does not bind the canonical E02 effect';
    end if;
    policy := valuation.facts->>'policyDigest';
    if policy is distinct from frontier.policy_digest then
        raise exception 'valuation does not bind the active frontier policy';
    end if;
    evidence := encode(sha256(convert_to(format('["%s","%s"]', source_fact, identity_fact), 'UTF8')), 'hex');
    if valuation.facts->>'evidenceDigest' is distinct from evidence then
        raise exception 'valuation does not bind the authenticated source and identity digests';
    end if;
    -- All placeholders have validated ASCII identifiers/digests. Preserve JS canonical key ordering.
    expected_accounting := encode(sha256(convert_to(format(
        '["lts.automated-fact.v1","%s","accounting",{"disposition":"clear","evidenceDigest":"%s","policyDigest":"%s","purposeId":"e02:checking-efficiency","resultDigest":"%s","scopeDigest":"%s","workId":"%s"}]',
        accounting_issuer, evidence, policy, result_digest, accounting_scope, canonical_work), 'UTF8')), 'hex');
    if expected_accounting <> accounting_fact then
        raise exception 'accounting digest does not bind the exact effect, result and scope';
    end if;
    artifact_transition := encode(sha256(convert_to('lts.e02-artifact-transition.v1' || chr(10) || baseline || chr(10) ||
        candidate, 'UTF8')), 'hex');
    insert into semantic_bindings values (result_digest, accounting_fact, review_frontier, accounting_scope,
        canonical_work, artifact_transition, comparison, source_fact, identity_fact, accounting_issuer)
        on conflict (valuation_digest, accounting_digest) do nothing;
    if found then
        return jsonb_build_object('status', 'semantic_binding_recorded', 'workId', canonical_work,
            'valuationDigest', result_digest, 'earned', false);
    end if;
    select * into strict old from semantic_bindings b where (b.valuation_digest, b.accounting_digest) = (result_digest, accounting_fact);
    if (old.frontier_digest, old.scope_digest, old.work_id, old.transition_digest, old.comparison,
        old.source_digest, old.identity_digest, old.accounting_issuer) is distinct from
        (review_frontier, accounting_scope, canonical_work, artifact_transition, comparison,
        source_fact, identity_fact, accounting_issuer) then
        raise exception 'semantic binding replay has different immutable inputs';
    end if;
    return jsonb_build_object('status', 'exact_replay', 'workId', canonical_work, 'valuationDigest', result_digest, 'earned', false);
end $$;

create function lts_automated_points.require_semantic_binding(result_digest text, accounting_fact text) returns void
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
begin
    perform require_shadow();
    perform pg_advisory_xact_lock_shared(270311, 0);
    if not exists (
        select from semantic_bindings b
        join valuations v on v.digest = b.valuation_digest
        join (select * from semantic_frontiers order by generation desc limit 1) f on f.digest = b.frontier_digest
        where (b.valuation_digest, b.accounting_digest, b.work_id) = (result_digest, accounting_fact, v.work_id)
        and v.facts->>'policyDigest' = f.policy_digest
        and (b.comparison[3], b.comparison[4], b.comparison[5]) = (f.workload_digest, f.toolchain_digest, f.protocol_digest)
    ) then
        raise exception 'exact semantic binding for the active frontier is required';
    end if;
end $$;

create function lts_automated_points.check_semantic_authorization() returns trigger
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
begin
    perform require_semantic_binding(new.valuation_digest, new.evidence_digest);
    return new;
end $$;

create function lts_automated_points.check_semantic_movement() returns trigger
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    permit authorizations;
    artifact_transition text;
    origin semantic_origins;
begin
    select * into strict permit from authorizations a where a.id = new.authorization_id;
    perform require_semantic_binding(new.valuation_digest, permit.evidence_digest);
    select b.transition_digest into strict artifact_transition from semantic_bindings b
        where (b.valuation_digest, b.accounting_digest) = (new.valuation_digest, permit.evidence_digest);
    perform pg_advisory_xact_lock(270312, hashtext(artifact_transition));
    select * into origin from semantic_origins o where o.transition_digest = artifact_transition;
    if new.previous_movement_digest is null then
        if origin.movement_digest is not null then
            raise exception 'the exact released artifact transition already has an original movement';
        end if;
        insert into semantic_origins values (artifact_transition, new.work_id, new.digest);
    elsif origin.work_id is distinct from new.work_id then
        raise exception 'correction does not bind the original artifact transition and work';
    end if;
    -- A frontier or transition lock can wait after the earlier custody trigger.
    if permit.expires_at <= clock_timestamp() then
        raise exception 'semantic authorization expired before movement';
    end if;
    return new;
end $$;

-- Run after 037's pair reservation and 035's custody check respectively.
create trigger zz_recognition_semantic_authorization before insert on lts_automated_points.authorizations
    for each row execute function lts_automated_points.check_semantic_authorization();
create trigger zz_recognition_semantic_movement before insert on lts_automated_points.movements
    for each row execute function lts_automated_points.check_semantic_movement();

revoke all on function lts_automated_points.activate_semantic_frontier(text, text, text, text, text),
    lts_automated_points.bind_semantic_effect(text, text, text, text, text, text, text, text, text, text, text, text),
    lts_automated_points.require_semantic_binding(text, text), lts_automated_points.check_semantic_authorization(),
    lts_automated_points.check_semantic_movement() from public;
grant usage on schema lts_automated_points to lts_automated_points_semantic, lts_recognition_shadow_custodian;
grant execute on function lts_automated_points.bind_semantic_effect(text, text, text, text, text, text, text, text, text, text, text, text)
    to lts_automated_points_semantic;
grant execute on function lts_automated_points.activate_semantic_frontier(text, text, text, text, text) to lts_recognition_shadow_custodian;
commit;
