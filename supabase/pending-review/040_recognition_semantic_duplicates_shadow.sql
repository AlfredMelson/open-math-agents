-- Disposable E02 only. Keep the existing journal writer and role separation.
begin;
select lts_automated_points.require_shadow();

alter function lts_automated_points.apply_shadow(text) rename to apply_shadow_journal;
revoke all on function lts_automated_points.apply_shadow_journal(text) from lts_automated_points_runner;

create function lts_automated_points.apply_shadow(event_id text) returns jsonb
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    outcome jsonb;
    candidate authorizations;
    original_digest text;
begin
    -- The journal path retains its exact-result and canonical-pair locks
    -- until this transaction ends, including when it reports a conflict.
    outcome := apply_shadow_journal(event_id);
    if outcome->>'status' is distinct from 'movement_conflict' then
        return outcome;
    end if;
    select * into strict candidate from authorizations a where a.id = event_id;
    if candidate.previous_movement_digest is not null then
        return outcome;
    end if;
    if (select paused from lts_recognition_shadow_control.scope where singleton for share) is distinct from false
        or candidate.expires_at <= clock_timestamp()
        or exists (select from lts_recognition_shadow_control.revoked_authorizations r where r.authorization_id = event_id) then
        return '{"status":"authorization_stale","earned":false}';
    end if;
    perform require_semantic_binding(candidate.valuation_digest, candidate.evidence_digest);
    if candidate.expires_at <= clock_timestamp() then
        return '{"status":"authorization_stale","earned":false}';
    end if;
    select m.digest into original_digest
    from semantic_bindings incoming
    join semantic_origins origin on origin.transition_digest = incoming.transition_digest
    join movements m on m.digest = origin.movement_digest
    join authorizations accepted on accepted.id = m.authorization_id
    join semantic_bindings prior on (prior.valuation_digest, prior.accounting_digest) =
        (m.valuation_digest, accepted.evidence_digest)
    join valuations initial_value on initial_value.digest = m.valuation_digest
    join valuations current_value on current_value.digest = incoming.valuation_digest
    where (incoming.valuation_digest, incoming.accounting_digest) = (candidate.valuation_digest, candidate.evidence_digest)
        and (incoming.work_id, incoming.comparison, incoming.scope_digest) =
            (prior.work_id, prior.comparison, prior.scope_digest)
        and (initial_value.facts - 'evidenceDigest') = (current_value.facts - 'evidenceDigest')
        and not exists (select from movements successor where successor.previous_movement_digest = m.digest);
    if found then
        return jsonb_build_object('status', 'duplicate_effect', 'movementDigest', original_digest, 'earned', false);
    end if;
    return outcome;
end $$;

revoke all on function lts_automated_points.apply_shadow(text) from public;
grant execute on function lts_automated_points.apply_shadow(text) to lts_automated_points_runner;
commit;
