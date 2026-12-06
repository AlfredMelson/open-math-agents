-- Disposable review only. Preserve valuation and authorization history and the frozen 029–036 sources.
begin;
select lts_automated_points.require_shadow();

create function lts_automated_points.reserve_authorization_scope() returns trigger
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    canonical_work text;
    accounting_purpose text;
begin
    perform require_shadow();
    select v.work_id, v.purpose_id into strict canonical_work, accounting_purpose
    from valuations v where v.digest = new.valuation_digest;
    -- authorize_shadow already owns the exact-result lock. Follow apply_shadow's lock order.
    perform pg_advisory_xact_lock(270292, hashtext(canonical_work || chr(31) || accounting_purpose));
    return new;
end $$;

revoke all on function lts_automated_points.reserve_authorization_scope() from public;
create trigger recognition_shadow_reserve_authorization_scope before insert on lts_automated_points.authorizations
    for each row execute function lts_automated_points.reserve_authorization_scope();

create or replace function lts_automated_points.apply_shadow(event_id text) returns jsonb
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
    -- An unsettled sibling may stop blocking only when its latest clear authorization is inactive.
    if exists (
        select from valuations v
        left join lateral (
            select a.id, a.coverage, a.overlap, a.expires_at from authorizations a
            where a.valuation_digest = v.digest order by a.sequence desc limit 1
        ) authority on true
        where (v.work_id, v.purpose_id) = (current_value.work_id, current_value.purpose_id)
          and v.previous_movement_digest is not distinct from current_value.previous_movement_digest
          and v.digest <> current_value.digest
          and (
              authority.coverage is distinct from 'complete' or authority.overlap is distinct from 'clear'
              or (authority.expires_at > clock_timestamp() and not exists (
                  select from lts_recognition_shadow_control.revoked_authorizations r
                  where r.authorization_id = authority.id
              ))
              or exists (select from movements settled where settled.valuation_digest = v.digest)
          )
    ) then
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

commit;
