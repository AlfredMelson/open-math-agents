-- Local review only. The frozen 029 source and historical rows are never rewritten.
-- Install in the disposable 029 rehearsal database over a Unix socket.
begin;

do $$
begin
    if current_database() <> 'contribution_points_v1_shadow'
       or inet_server_addr() is not null
       or current_setting('lts_automated_points.mode', true) is distinct from 'shadow' then
        raise exception 'automated contribution writer requires the isolated shadow database';
    end if;
end $$;

create role lts_automated_points_scorer nologin;
create role lts_automated_points_accounting nologin;
create role lts_automated_points_runner nologin;

create schema lts_automated_points;
revoke all on schema lts_automated_points from public;

create table lts_automated_points.policies (
    policy_id text not null,
    revision text not null,
    digest text not null check (digest ~ '^[0-9a-f]{64}$'),
    rule_id text not null check (rule_id = 'E02-matched-cpu-v1'),
    band text not null check (band in ('limited', 'substantive', 'material', 'major')),
    minor bigint not null check (minor > 0 and minor <= 9007199254740991),
    primary key (policy_id, revision, digest, rule_id, band)
);

create table lts_automated_points.valuations (
    digest text primary key,
    payload text not null,
    work_id text not null,
    purpose_id text not null,
    facts jsonb not null,
    previous_movement_digest text
);
create index on lts_automated_points.valuations (work_id, purpose_id, previous_movement_digest);

create table lts_automated_points.authorizations (
    id text primary key,
    sequence bigint generated always as identity unique,
    valuation_digest text not null references lts_automated_points.valuations (digest),
    evidence_digest text not null,
    coverage text not null check (coverage in ('complete', 'incomplete', 'unknown')),
    overlap text not null check (overlap in ('clear', 'equivalent', 'unknown', 'partial')),
    previous_movement_digest text,
    expires_at timestamptz not null
);
create index on lts_automated_points.authorizations (valuation_digest, sequence desc);

create table lts_automated_points.movements (
    digest text primary key,
    sequence bigint generated always as identity unique,
    work_id text not null,
    purpose_id text not null,
    valuation_digest text not null unique references lts_automated_points.valuations (digest),
    authorization_id text not null unique references lts_automated_points.authorizations (id),
    previous_movement_digest text unique references lts_automated_points.movements (digest)
);
create unique index on lts_automated_points.movements (work_id, purpose_id)
    where previous_movement_digest is null;
create index on lts_automated_points.movements (work_id, purpose_id, sequence desc);

create function lts_automated_points.require_shadow() returns void
language plpgsql stable set search_path = pg_catalog, lts_automated_points as $$
begin
    if current_database() <> 'contribution_points_v1_shadow'
       or inet_server_addr() is not null
       or current_setting('lts_automated_points.mode', true) is distinct from 'shadow' then
        raise exception 'automated contribution writer is disabled';
    end if;
    if current_setting('transaction_isolation') <> 'read committed' then
        raise exception 'shadow reservation requires read committed isolation';
    end if;
end $$;

create function lts_automated_points.valid_id(value text) returns boolean
language sql immutable strict as $$
    select value collate "C" ~ '^[a-z0-9][a-z0-9_.:-]{0,159}$'
$$;

create function lts_automated_points.record_valuation(
    payload_text text, claimed_digest text, previous_movement text default null
) returns jsonb
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    parsed json;
    candidate_facts jsonb;
    work text;
    purpose text;
    rate bigint;
    item json;
    beneficiary text;
    entitlement text;
    previous_beneficiary text;
    count_beneficiaries integer;
    position integer := 0;
    expected_share bigint;
    total numeric := 0;
    recorded valuations;
    predecessor valuations;
begin
    perform require_shadow();
    if payload_text is null or octet_length(payload_text) > 65536
       or claimed_digest is distinct from encode(sha256(convert_to(payload_text, 'UTF8')), 'hex') then
        raise exception 'valuation bytes do not match the claimed digest';
    end if;

    parsed := payload_text::json;
    candidate_facts := parsed::jsonb;
    if jsonb_typeof(candidate_facts) <> 'object' then
        raise exception 'invalid valuation shape';
    end if;
    if (select count(*) from json_object_keys(parsed)) <> 10
       or not candidate_facts ?& array['policyId', 'policyRevision', 'policyDigest', 'evidenceDigest', 'ruleId',
                           'workId', 'purposeId', 'band', 'amountMinor', 'allocations']
       or exists (select from jsonb_each(candidate_facts - 'amountMinor' - 'allocations') where jsonb_typeof(value) <> 'string') then
        raise exception 'invalid valuation shape';
    end if;
    if coalesce(candidate_facts->>'evidenceDigest', '') !~ '^[0-9a-f]{64}$'
       or jsonb_typeof(candidate_facts->'amountMinor') <> 'number'
       or (parsed->>'amountMinor') !~ '^[1-9][0-9]{0,15}$' then
        raise exception 'invalid valuation evidence or amount';
    end if;

    work := candidate_facts->>'workId';
    purpose := candidate_facts->>'purposeId';
    if not valid_id(work) or purpose is distinct from 'e02:checking-efficiency' then
        raise exception 'invalid canonical work or purpose';
    end if;

    select p.minor into rate from policies p where
      (p.policy_id, p.revision, p.digest, p.rule_id, p.band) =
      (candidate_facts->>'policyId', candidate_facts->>'policyRevision', candidate_facts->>'policyDigest', candidate_facts->>'ruleId', candidate_facts->>'band');
    if rate is null or rate::text is distinct from parsed->>'amountMinor' then
        raise exception 'unknown policy rule or amount does not match the registered band';
    end if;

    if jsonb_typeof(candidate_facts->'allocations') <> 'array' then
        raise exception 'invalid allocations';
    end if;
    if jsonb_array_length(candidate_facts->'allocations') not between 1 and 64 then
        raise exception 'invalid allocations';
    end if;
    count_beneficiaries := jsonb_array_length(candidate_facts->'allocations');

    for item in select value from json_array_elements(parsed->'allocations') loop
        if json_typeof(item) <> 'object' then
            raise exception 'invalid entitlement shape';
        end if;
        if (select count(*) from json_object_keys(item)) <> 3
           or not item::jsonb ?& array['beneficiaryId', 'entitlementId', 'minor']
           or json_typeof(item->'beneficiaryId') <> 'string'
           or json_typeof(item->'entitlementId') <> 'string'
           or json_typeof(item->'minor') <> 'number'
           or (item->>'minor') !~ '^[1-9][0-9]{0,15}$' then
            raise exception 'invalid entitlement shape';
        end if;
        beneficiary := item->>'beneficiaryId';
        entitlement := item->>'entitlementId';
        if not valid_id(beneficiary) or beneficiary collate "C" <= previous_beneficiary collate "C"
           or entitlement is distinct from encode(sha256(convert_to(
                format('["%s","%s","%s"]', work, purpose, beneficiary), 'UTF8')), 'hex') then
            raise exception 'unordered, duplicate or unbound beneficiary entitlement';
        end if;
        position := position + 1;
        expected_share := rate / count_beneficiaries
            + case when position <= rate % count_beneficiaries then 1 else 0 end;
        if (item->>'minor')::numeric <> expected_share then
            raise exception 'allocations do not match the E02 equal-share rule';
        end if;
        previous_beneficiary := beneficiary;
        total := total + (item->>'minor')::numeric;
    end loop;
    if total <> rate then
        raise exception 'beneficiary allocations do not conserve the registered amount';
    end if;

    perform pg_advisory_xact_lock(270292, hashtext(work || chr(31) || purpose));
    select * into recorded from valuations v where v.digest = claimed_digest;
    if found then
        if (recorded.payload, recorded.previous_movement_digest) is distinct from (payload_text, previous_movement) then
            raise exception 'valuation digest has different bytes or scorer lineage';
        end if;
        return jsonb_build_object('status', 'exact_replay', 'valuationDigest', claimed_digest, 'earned', false);
    end if;
    if previous_movement is not null then
        select v.* into predecessor from movements m join valuations v on m.valuation_digest = v.digest
        where m.digest = previous_movement and (m.work_id, m.purpose_id) = (work, purpose);
        if not found then
            raise exception 'scorer correction lacks an exact predecessor movement';
        end if;
        if (predecessor.facts->>'policyId', predecessor.facts->>'policyRevision', predecessor.facts->>'policyDigest',
            predecessor.facts->>'ruleId') is distinct from
           (candidate_facts->>'policyId', candidate_facts->>'policyRevision', candidate_facts->>'policyDigest', candidate_facts->>'ruleId') then
            return '{"status":"historical_policy_preserved","earned":false}';
        end if;
        if predecessor.facts->>'evidenceDigest' is not distinct from candidate_facts->>'evidenceDigest' then
            return '{"status":"correction_needs_new_evidence","earned":false}';
        end if;
    end if;
    select * into recorded from valuations v where (v.work_id, v.purpose_id) = (work, purpose)
      and v.previous_movement_digest is not distinct from previous_movement and v.facts = candidate_facts;
    if found then
        return jsonb_build_object('status', 'equivalent_payload', 'valuationDigest', recorded.digest, 'earned', false);
    end if;
    insert into valuations values (claimed_digest, payload_text, work, purpose, candidate_facts, previous_movement);
    return jsonb_build_object('status', 'valuation_recorded', 'valuationDigest', claimed_digest, 'earned', false);
end $$;

create function lts_automated_points.authorize_shadow(
    event_id text, result_digest text, accounting_evidence_digest text,
    coverage text, overlap text, previous_movement text, expires_at timestamptz
) returns jsonb
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    recorded authorizations;
begin
    perform require_shadow();
    if valid_id(event_id) is not true or coalesce(accounting_evidence_digest, '') !~ '^[0-9a-f]{64}$'
       or (previous_movement is not null and previous_movement !~ '^[0-9a-f]{64}$')
       or expires_at is null or not isfinite(expires_at) then
        raise exception 'invalid accounting authorization references';
    end if;
    -- Serialize later clearance and execution of this exact result.
    perform pg_advisory_xact_lock(270304, hashtext(result_digest));
    if not exists (select from valuations v where v.digest = result_digest
           and v.previous_movement_digest is not distinct from previous_movement) then
        raise exception 'accounting authorization differs from exact scorer lineage';
    end if;
    insert into authorizations (id, valuation_digest, evidence_digest, coverage, overlap, previous_movement_digest, expires_at)
        values (event_id, result_digest, accounting_evidence_digest, coverage, overlap, previous_movement, expires_at)
        on conflict (id) do nothing;
    if not found then
        select * into recorded from authorizations a where a.id = event_id;
        if (recorded.valuation_digest, recorded.evidence_digest, recorded.coverage, recorded.overlap,
            recorded.previous_movement_digest, recorded.expires_at) is distinct from
           (result_digest, accounting_evidence_digest, coverage, overlap, previous_movement, expires_at) then
            raise exception 'accounting authorization ID has different bound inputs';
        end if;
        return jsonb_build_object('status', 'exact_replay', 'authorizationId', event_id, 'earned', false);
    end if;
    return jsonb_build_object('status', 'authorization_recorded', 'authorizationId', event_id, 'earned', false);
end $$;

create function lts_automated_points.apply_shadow(event_id text) returns jsonb
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    grant_row authorizations;
    current_value valuations;
    prior_value valuations;
    latest movements;
    movement_digest text;
begin
    perform require_shadow();
    select * into grant_row from authorizations a where a.id = event_id;
    if not found then
        return '{"status":"authorization_missing","earned":false}';
    end if;
    perform pg_advisory_xact_lock(270304, hashtext(grant_row.valuation_digest));

    select * into current_value from valuations v where v.digest = grant_row.valuation_digest;
    -- The exact canonical pair shares 029's reservation lock in this disposable database.
    perform pg_advisory_xact_lock(270292, hashtext(current_value.work_id || chr(31) || current_value.purpose_id));

    select m.digest into movement_digest from movements m where m.authorization_id = event_id;
    if found then
        return jsonb_build_object('status', 'exact_replay', 'movementDigest', movement_digest, 'earned', false);
    end if;

    if grant_row.id is distinct from (select a.id from authorizations a where a.valuation_digest = grant_row.valuation_digest
           order by a.sequence desc limit 1) or grant_row.expires_at <= clock_timestamp() then
        return '{"status":"authorization_stale","earned":false}';
    end if;
    if grant_row.overlap = 'equivalent' then
        return '{"status":"prior_equivalent","earned":false}';
    end if;
    if grant_row.coverage <> 'complete' or grant_row.overlap <> 'clear' then
        return '{"status":"pending_accounting","earned":false}';
    end if;
    if exists (select from contribution_points_v1.pools p where (p.work_id, p.basis) =
        (current_value.work_id, current_value.purpose_id)) then
        return '{"status":"legacy_overlap","earned":false}';
    end if;

    select * into latest from movements m where (m.work_id, m.purpose_id) =
        (current_value.work_id, current_value.purpose_id) order by m.sequence desc limit 1;
    if latest.digest is distinct from grant_row.previous_movement_digest then
        return '{"status":"movement_conflict","earned":false}';
    end if;
    if exists (select from valuations v where (v.work_id, v.purpose_id) =
        (current_value.work_id, current_value.purpose_id)
        and v.previous_movement_digest is not distinct from current_value.previous_movement_digest
        and v.digest <> current_value.digest) then
        return '{"status":"competing_valuations","earned":false}';
    end if;
    if latest.digest is not null then
        select * into prior_value from valuations v where v.digest = latest.valuation_digest;
        if (prior_value.facts->>'policyId', prior_value.facts->>'policyRevision', prior_value.facts->>'policyDigest',
            prior_value.facts->>'ruleId') is distinct from
           (current_value.facts->>'policyId', current_value.facts->>'policyRevision', current_value.facts->>'policyDigest',
            current_value.facts->>'ruleId') then
            return '{"status":"historical_policy_preserved","earned":false}';
        end if;
        if prior_value.facts->>'evidenceDigest' is not distinct from current_value.facts->>'evidenceDigest'
           or exists (select from movements m where m.valuation_digest = current_value.digest) then
            return '{"status":"correction_needs_new_evidence","earned":false}';
        end if;
    end if;

    movement_digest := encode(sha256(convert_to(jsonb_build_array(
        'automated-shadow-v1', event_id, current_value.digest, latest.digest)::text, 'UTF8')), 'hex');
    insert into movements (digest, work_id, purpose_id, valuation_digest, authorization_id, previous_movement_digest)
        values (movement_digest, current_value.work_id, current_value.purpose_id, current_value.digest, event_id, latest.digest);
    return jsonb_build_object('status', 'hypothetical_recorded', 'movementDigest', movement_digest, 'earned', false);
end $$;

create function lts_automated_points.reserve_legacy_pool() returns trigger
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
begin
    if current_setting('transaction_isolation') <> 'read committed' then
        raise exception 'shadow reservation requires read committed isolation';
    end if;
    perform pg_advisory_xact_lock(270292, hashtext(new.work_id || chr(31) || new.basis));
    if exists (select from movements m where (m.work_id, m.purpose_id) = (new.work_id, new.basis)) then
        raise exception 'canonical pool is already reserved by automated shadow';
    end if;
    return new;
end $$;

create trigger lts_automated_shadow_exclusivity before insert on contribution_points_v1.pools
    for each row execute function lts_automated_points.reserve_legacy_pool();

-- The current and predecessor allocations remain immutable. Corrections can restore, remove or move shares.
create view lts_automated_points.movement_deltas as
    select m.digest as movement_digest, m.previous_movement_digest, m.work_id, m.purpose_id,
           coalesce(next_share->>'entitlementId', previous_share->>'entitlementId') as entitlement_id,
           coalesce(next_share->>'beneficiaryId', previous_share->>'beneficiaryId') as beneficiary_id,
           coalesce((next_share->>'minor')::bigint, 0) - coalesce((previous_share->>'minor')::bigint, 0) as delta_minor,
           false as earned
    from lts_automated_points.movements m
    join lts_automated_points.valuations v on v.digest = m.valuation_digest
    left join lts_automated_points.movements old on old.digest = m.previous_movement_digest
    left join lts_automated_points.valuations p on p.digest = old.valuation_digest
    cross join lateral (
        select next_share, previous_share
        from jsonb_array_elements(v.facts->'allocations') as n(next_share)
        full join jsonb_array_elements(p.facts->'allocations') as o(previous_share)
            on next_share->>'entitlementId' = previous_share->>'entitlementId'
    ) shares;

revoke all on all functions in schema lts_automated_points from public;
grant usage on schema lts_automated_points to lts_automated_points_scorer, lts_automated_points_accounting, lts_automated_points_runner;
grant execute on function lts_automated_points.record_valuation(text, text, text) to lts_automated_points_scorer;
grant execute on function lts_automated_points.authorize_shadow(text, text, text, text, text, text, timestamptz)
    to lts_automated_points_accounting;
grant execute on function lts_automated_points.apply_shadow(text) to lts_automated_points_runner;

commit;
