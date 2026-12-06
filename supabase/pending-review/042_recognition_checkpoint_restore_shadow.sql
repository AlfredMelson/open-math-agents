-- Private strict-writer recovery. The independent checkpoint must be retained outside the database backup.
begin;
select lts_automated_points.require_shadow();

create table lts_automated_points.strict_restore (
    singleton boolean primary key check (singleton),
    quarantine_epoch bigint,
    checkpoint jsonb,
    custody_digest text
);
insert into lts_automated_points.strict_restore (singleton) values (true);

create function lts_automated_points.strict_journal_digest() returns jsonb
language plpgsql stable security definer set search_path = pg_catalog, lts_automated_points set timezone = 'UTC' as $$
declare
    source regclass;
    rows_found bigint;
    table_digest text;
    pin jsonb := '{}'::jsonb;
begin
    perform require_shadow();
    -- Fixed, independently retained source state. The outbox projection time
    -- and derived snapshots can be rebuilt and are excluded from the anchor.
    foreach source in array array['policies', 'valuations', 'authorizations', 'movements',
        'semantic_frontiers', 'semantic_frontier_edges', 'semantic_bindings', 'semantic_origins',
        'lts_recognition_shadow_control.revoked_authorizations', 'lts_recognition_projection.outbox',
        'lts_recognition_delta.publication_policy_sets']::regclass[] loop
        execute format($query$
            select count(*), encode(sha256(convert_to(coalesce(string_agg(h, '' order by h collate "C"), ''), 'UTF8')), 'hex')
            from (select encode(sha256(convert_to((to_jsonb(row_data) - 'projected_at')::text, 'UTF8')), 'hex') h
                  from %s row_data limit 4097) bounded
        $query$, source) into rows_found, table_digest;
        if rows_found > 4096 then
            raise exception 'strict restore exceeds the independently audited journal limit';
        end if;
        pin := pin || jsonb_build_object(source::text, jsonb_build_array(rows_found, table_digest));
    end loop;
    return jsonb_build_object('movementCount', pin->'movements'->0,
        'tailMovementDigest', (select digest from movements order by sequence desc limit 1),
        'journalDigest', encode(sha256(convert_to(pin::text, 'UTF8')), 'hex'));
end $$;

create function lts_automated_points.strict_restore_checkpoint() returns jsonb
language plpgsql stable security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    published lts_recognition_delta.pointer;
begin
    perform require_shadow();
    select * into strict published from lts_recognition_delta.pointer where singleton;
    if published.scope_digest is null or (select quarantine_epoch from strict_restore where singleton) is not null then
        raise exception 'an active strict scope is required to export a checkpoint';
    end if;
    return strict_journal_digest() || jsonb_build_object('epoch', published.epoch, 'scopeDigest', published.scope_digest);
end $$;

create function lts_automated_points.quarantine_strict_restore(expected jsonb, evidence text) returns bigint
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    current_restore strict_restore;
    minimum_epoch bigint := 1;
    next_epoch bigint;
begin
    perform require_shadow();
    if not lts_recognition_snapshot.is_digest(evidence) then raise exception 'invalid recovery custody digest'; end if;
    if expected is not null then
        if jsonb_typeof(expected) is distinct from 'object' or not expected ?& array['epoch','scopeDigest','movementCount','journalDigest','tailMovementDigest']
            or coalesce(expected->>'epoch' !~ '^[1-9][0-9]{0,14}$', true)
            or coalesce(expected->>'movementCount' !~ '^(0|[1-9][0-9]{0,3})$', true)
            or not lts_recognition_snapshot.is_digest(expected->>'scopeDigest')
            or not lts_recognition_snapshot.is_digest(expected->>'journalDigest')
            or (expected->>'movementCount' = '0' and expected->'tailMovementDigest' <> 'null'::jsonb)
            or (expected->>'movementCount' <> '0' and not lts_recognition_snapshot.is_digest(expected->>'tailMovementDigest'))
            or jsonb_typeof(expected->'epoch') <> 'number' or jsonb_typeof(expected->'movementCount') <> 'number' then
            raise exception 'invalid independent recovery checkpoint';
        end if;
        if (select count(*) from jsonb_object_keys(expected)) <> 5 then
            raise exception 'invalid independent recovery checkpoint fields';
        end if;
        minimum_epoch := (expected->>'epoch')::bigint + 1;
    end if;
    select * into strict current_restore from strict_restore where singleton for update;
    if current_restore.quarantine_epoch is not null then
        if current_restore.checkpoint is distinct from expected or current_restore.custody_digest is distinct from evidence then
            raise exception 'a quarantined restore cannot substitute its independent checkpoint';
        end if;
        return current_restore.quarantine_epoch;
    end if;

    -- Apply before opening restored sockets to ordinary callers. Pause holds
    -- an existing write boundary; the role gates also withhold old exact acknowledgements.
    perform lts_recognition_shadow_control.set_paused(true);
    revoke execute on function apply_shadow(text) from lts_automated_points_runner;
    revoke execute on function record_valuation(text, text, text) from lts_automated_points_scorer;
    revoke execute on function authorize_shadow(text, text, text, text, text, text, timestamptz) from lts_automated_points_accounting;
    revoke execute on function bind_semantic_effect(text, text, text, text, text, text, text, text, text, text, text, text)
        from lts_automated_points_semantic;
    revoke execute on function lts_recognition_delta.advance_epoch(text, bigint, text)
        from lts_recognition_snapshot_custodian;
    revoke execute on function lts_recognition_delta.publish_cut(bigint, text, text, timestamptz)
        from lts_recognition_snapshot_publisher;
    next_epoch := lts_recognition_delta.advance_epoch(null, minimum_epoch, evidence);
    update strict_restore set quarantine_epoch = next_epoch, checkpoint = expected, custody_digest = evidence where singleton;
    return next_epoch;
end $$;

create function lts_automated_points.resume_strict_restore(evidence text) returns jsonb
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    current_restore strict_restore;
    found_state jsonb;
    expected jsonb;
    prior_policies lts_recognition_delta.publication_policy_sets;
    next_epoch bigint;
begin
    perform require_shadow();
    select * into strict current_restore from strict_restore where singleton for update;
    if current_restore.quarantine_epoch is null or current_restore.custody_digest is distinct from evidence then
        raise exception 'no matching quarantined recovery';
    end if;
    expected := current_restore.checkpoint;
    if expected is null then return '{"status":"withdraw_missing_anchor","earned":false}'; end if;
    -- Hold the same pause and frontier order as a movement commit. A
    -- concurrent custody change must be visible to the checkpoint check or
    -- wait until this authorization has committed.
    perform 1 from lts_recognition_shadow_control.scope where singleton for update;
    perform pg_advisory_xact_lock(270311, 0);
    lock table lts_recognition_shadow_control.revoked_authorizations in share mode;
    found_state := strict_journal_digest();
    if (found_state->>'movementCount')::bigint < (expected->>'movementCount')::bigint then
        return '{"status":"withdraw_restored_behind_anchor","earned":false}';
    elsif (found_state->>'movementCount')::bigint > (expected->>'movementCount')::bigint then
        return '{"status":"withdraw_unanchored_tail","earned":false}';
    elsif found_state->'tailMovementDigest' is distinct from expected->'tailMovementDigest' then
        return '{"status":"withdraw_fork","earned":false}';
    elsif found_state <> (expected - 'epoch' - 'scopeDigest') then
        return '{"status":"withdraw_checkpoint_mismatch","earned":false}';
    end if;

    next_epoch := lts_recognition_delta.advance_epoch(expected->>'scopeDigest', current_restore.quarantine_epoch + 1, evidence);
    select * into prior_policies from lts_recognition_delta.publication_policy_sets
        where epoch = (expected->>'epoch')::bigint and scope_digest = expected->>'scopeDigest';
    if found then
        perform lts_recognition_delta.pin_publication_policies(next_epoch, expected->>'scopeDigest',
            prior_policies.anchor_digest, to_json(prior_policies.policy_digests)::text, evidence);
    end if;
    update strict_restore set quarantine_epoch = null, checkpoint = null, custody_digest = null where singleton;
    perform lts_recognition_shadow_control.set_paused(false);
    grant execute on function apply_shadow(text) to lts_automated_points_runner;
    grant execute on function record_valuation(text, text, text) to lts_automated_points_scorer;
    grant execute on function authorize_shadow(text, text, text, text, text, text, timestamptz) to lts_automated_points_accounting;
    grant execute on function bind_semantic_effect(text, text, text, text, text, text, text, text, text, text, text, text)
        to lts_automated_points_semantic;
    grant execute on function lts_recognition_delta.advance_epoch(text, bigint, text)
        to lts_recognition_snapshot_custodian;
    grant execute on function lts_recognition_delta.publish_cut(bigint, text, text, timestamptz)
        to lts_recognition_snapshot_publisher;
    -- The pointer has no visible cut until the normal independent rebuild.
    return jsonb_build_object('status', 'resumed', 'epoch', next_epoch, 'earned', false);
end $$;

revoke all on function lts_automated_points.strict_journal_digest(),
    lts_automated_points.strict_restore_checkpoint(), lts_automated_points.quarantine_strict_restore(jsonb, text),
    lts_automated_points.resume_strict_restore(text) from public;
grant usage on schema lts_automated_points to lts_recognition_snapshot_reconciler;
grant execute on function lts_automated_points.strict_restore_checkpoint() to lts_recognition_snapshot_reconciler;
grant execute on function lts_automated_points.quarantine_strict_restore(jsonb, text),
    lts_automated_points.resume_strict_restore(text) to lts_recognition_shadow_custodian;
commit;
