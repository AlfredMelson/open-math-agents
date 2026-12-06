-- TRC1, disposable shadow only. The authoritative 030 journal and 031 projector stay unchanged.
begin;
select lts_automated_points.require_shadow();

create schema lts_recognition_snapshot;
revoke all on schema lts_recognition_snapshot from public;
create role lts_recognition_snapshot_builder nologin;
create role lts_recognition_snapshot_reconciler nologin;
create role lts_recognition_snapshot_publisher nologin;
create role lts_recognition_snapshot_reader nologin;
create role lts_recognition_snapshot_custodian nologin;

create table lts_recognition_snapshot.cuts (
    generation bigint generated always as identity primary key,
    epoch bigint not null,
    scope_digest text not null,
    policy_digest text not null,
    projection_revision bigint not null,
    captured_at timestamptz not null,
    member_count bigint not null,
    member_digest text not null
);
create table lts_recognition_snapshot.members (
    generation bigint not null references lts_recognition_snapshot.cuts(generation),
    movement_sequence bigint not null,
    movement_digest text not null,
    primary key (generation, movement_sequence)
);
create table lts_recognition_snapshot.activity (
    generation bigint not null,
    beneficiary_id text collate "C" not null,
    movement_sequence bigint not null,
    delta_minor bigint not null,
    primary key (generation, beneficiary_id, movement_sequence),
    foreign key (generation, movement_sequence) references lts_recognition_snapshot.members(generation, movement_sequence)
);
create table lts_recognition_snapshot.totals (
    generation bigint not null references lts_recognition_snapshot.cuts(generation),
    beneficiary_id text collate "C" not null,
    amount_minor bigint not null check (amount_minor > 0),
    primary key (generation, beneficiary_id)
);
create index on lts_recognition_snapshot.totals (generation, amount_minor desc, beneficiary_id desc);
create table lts_recognition_snapshot.reconciliations (
    generation bigint primary key references lts_recognition_snapshot.cuts(generation),
    evidence_digest text not null
);
create table lts_recognition_snapshot.pointer (
    singleton boolean primary key check (singleton),
    epoch bigint not null check (epoch >= 1),
    scope_digest text,
    generation bigint references lts_recognition_snapshot.reconciliations(generation),
    valid_until timestamptz,
    authority_digest text
);
insert into lts_recognition_snapshot.pointer values (true, 1, null, null, null, null);
create table lts_recognition_snapshot.controls (
    epoch bigint primary key,
    scope_digest text,
    evidence_digest text not null,
    integrity_cut bigint references lts_recognition_snapshot.cuts(generation),
    recorded_at timestamptz not null default clock_timestamp()
);

create function lts_recognition_snapshot.is_digest(value text) returns boolean
language sql immutable as $$
    select coalesce(value collate "C" ~ '^[0-9a-f]{64}$', false)
$$;

-- A custodian can clear a published scope immediately. Restored callers must carry an
-- independently retained minimum epoch before serving a restored database.
create function lts_recognition_snapshot.advance_epoch(next_scope text, minimum_epoch bigint, evidence text)
returns bigint language plpgsql security definer set search_path = pg_catalog, lts_recognition_snapshot as $$
declare next_epoch bigint;
begin
    perform lts_automated_points.require_shadow();
    if minimum_epoch is null or minimum_epoch < 1 or not is_digest(evidence)
       or (next_scope is not null and not is_digest(next_scope)) then
        raise exception 'expected exact scope, epoch floor and custody evidence';
    end if;
    update pointer set epoch = greatest(epoch + 1, minimum_epoch), scope_digest = next_scope,
        generation = null, valid_until = null, authority_digest = null
        where singleton returning epoch into next_epoch;
    insert into controls(epoch, scope_digest, evidence_digest) values (next_epoch, next_scope, evidence);
    return next_epoch;
end $$;

create function lts_recognition_snapshot.prepare_cut(expected_epoch bigint, expected_scope text, expected_policy text)
returns jsonb language plpgsql security definer set search_path = pg_catalog, lts_recognition_snapshot as $$
declare reply jsonb;
begin
    perform lts_automated_points.require_shadow();
    if expected_epoch is null or expected_epoch < 1 or not is_digest(expected_scope) or not is_digest(expected_policy) then
        raise exception 'invalid cut binding';
    end if;
    -- One MVCC statement pins exact visible committed membership, activity and totals.
    -- Neither the source writer nor the projector waits for publication work.
    with scope as materialized (
        select p.epoch, pc.revision
        from pointer p cross join lts_recognition_projection.projection_checkpoint pc
        where p.singleton and pc.singleton and p.epoch = expected_epoch and p.scope_digest = expected_scope
          and exists (select from lts_automated_points.policies where digest = expected_policy)
          and not exists (select from lts_recognition_projection.outbox where projected_at is null)
    ), exact_members as materialized (
        select o.movement_sequence, o.movement_digest, v.facts->>'policyDigest' as observed_policy
        from scope
        cross join lts_recognition_projection.outbox o
        join lts_automated_points.movements m on (m.sequence, m.digest) = (o.movement_sequence, o.movement_digest)
        join lts_automated_points.valuations v on v.digest = m.valuation_digest
    ), manifest as (
        select count(*) as count, coalesce(bool_and(observed_policy is not distinct from expected_policy), true) as matches_policy,
            encode(sha256(convert_to(coalesce(string_agg(
                movement_sequence::text || ':' || movement_digest || chr(10), '' order by movement_sequence), ''), 'UTF8')), 'hex') as digest
        from exact_members
    ), cut as (
        insert into cuts(epoch, scope_digest, policy_digest, projection_revision, captured_at, member_count, member_digest)
        select scope.epoch, expected_scope, expected_policy, scope.revision, statement_timestamp(), manifest.count, manifest.digest
        from scope cross join manifest
        where manifest.matches_policy
          and manifest.count = (select count(*) from lts_automated_points.movements)
          and manifest.count = (select count(*) from lts_recognition_projection.outbox)
        returning *
    ), add_members as (
        insert into members select cut.generation, m.movement_sequence, m.movement_digest
        from cut cross join exact_members m
        returning generation, movement_sequence
    ), add_activity as (
        insert into activity
        select m.generation, a.beneficiary_id, a.movement_sequence, a.delta_minor
        from add_members m join lts_recognition_projection.beneficiary_activity a using (movement_sequence)
    ), add_totals as (
        insert into totals
        select cut.generation, t.beneficiary_id, t.amount_minor
        from cut cross join lts_recognition_projection.beneficiary_totals t where t.amount_minor > 0
    )
    select jsonb_build_object('status', 'prepared', 'earned', false, 'cut', to_jsonb(cut))
    into reply from cut;
    return coalesce(reply, '{"status":"cut_incomplete_or_scope_changed","earned":false}'::jsonb);
end $$;

create function lts_recognition_snapshot.certify_cut(target bigint, expected_count bigint, expected_members text,
    expected_scope text, expected_policy text, evidence text)
returns boolean language plpgsql security definer set search_path = pg_catalog, lts_recognition_snapshot as $$
begin
    perform lts_automated_points.require_shadow();
    if not is_digest(evidence) or not exists (
        select from cuts where generation = target and member_count = expected_count
        and member_digest = expected_members and scope_digest = expected_scope and policy_digest = expected_policy
    ) then return false; end if;
    insert into reconciliations(generation, evidence_digest) values (target, evidence)
        on conflict (generation) do nothing;
    return exists (select from reconciliations where generation = target and evidence_digest = evidence);
end $$;

-- A known integrity failure is different from ordinary pending work. A scoped audit
-- failure revokes the current epoch even when a separate projector transaction is busy.
create function lts_recognition_snapshot.report_integrity_failure(target bigint, evidence text)
returns bigint language plpgsql security definer set search_path = pg_catalog, lts_recognition_snapshot as $$
declare next_epoch bigint;
begin
    perform lts_automated_points.require_shadow();
    if not is_digest(evidence) then raise exception 'expected integrity issue evidence digest'; end if;
    update pointer p set epoch = p.epoch + 1, scope_digest = null,
        generation = null, valid_until = null, authority_digest = null
    from cuts c where p.singleton and c.generation = target and p.epoch = c.epoch and p.scope_digest = c.scope_digest
    returning p.epoch into next_epoch;
    if not found then return null; end if;
    insert into controls(epoch, evidence_digest, integrity_cut) values (next_epoch, evidence, target);
    return next_epoch;
end $$;

-- A reconciler can see only authoritative rows named by an immutable prepared cut.
create function lts_recognition_snapshot.reconciliation_source(target bigint)
returns setof jsonb language plpgsql stable security definer set search_path = pg_catalog, lts_recognition_snapshot as $$
begin
    perform lts_automated_points.require_shadow();
    return query select jsonb_build_object(
        'sequence', m.sequence, 'movement_digest', m.digest, 'work_id', m.work_id,
        'purpose_id', m.purpose_id, 'previous_movement_digest', m.previous_movement_digest,
        'valuation_digest', v.digest, 'payload', v.payload, 'scorer_previous', v.previous_movement_digest,
        'authorization', to_jsonb(a), 'expiry_passed_at_recording', a.expires_at <= o.recorded_at
    )
    from members c
    join lts_automated_points.movements m on (m.sequence, m.digest) = (c.movement_sequence, c.movement_digest)
    join lts_automated_points.valuations v on v.digest = m.valuation_digest
    join lts_automated_points.authorizations a on a.id = m.authorization_id
    join lts_recognition_projection.outbox o on (o.movement_sequence, o.movement_digest) = (m.sequence, m.digest)
    where c.generation = target
    order by c.movement_sequence;
end
$$;

create function lts_recognition_snapshot.publish_cut(target bigint, expected_evidence text,
    authority text, expires_at timestamptz)
returns boolean language plpgsql security definer set search_path = pg_catalog, lts_recognition_snapshot as $$
begin
    perform lts_automated_points.require_shadow();
    if not is_digest(authority) or expires_at is null or not isfinite(expires_at)
       or expires_at <= clock_timestamp() then return false; end if;
    update pointer p set generation = c.generation, valid_until = expires_at, authority_digest = authority
        from cuts c join reconciliations r using (generation)
        where p.singleton and c.generation = target and p.epoch = c.epoch and p.scope_digest = c.scope_digest
          and (p.generation is null or (c.generation > p.generation and c.projection_revision >= (
              select active.projection_revision from cuts active where active.generation = p.generation
          )))
          and r.evidence_digest = expected_evidence and expires_at <= c.captured_at + interval '5 minutes';
    return found;
end $$;

create function lts_recognition_snapshot.visible_cut(expected_scope text, minimum_epoch bigint)
returns lts_recognition_snapshot.pointer
language sql stable set search_path = pg_catalog, lts_recognition_snapshot as $$
    select p from pointer p where p.singleton and p.scope_digest = expected_scope
      and minimum_epoch >= 1 and p.epoch >= minimum_epoch
      and p.generation is not null and p.valid_until > statement_timestamp()
$$;

create function lts_recognition_snapshot.leaderboard(expected_scope text, minimum_epoch bigint,
    cursor_epoch bigint, cursor_generation bigint, after_minor bigint, after_id text, page_size integer)
returns jsonb language plpgsql stable security definer set search_path = pg_catalog, lts_recognition_snapshot as $$
declare published pointer; items jsonb;
begin
    perform lts_automated_points.require_shadow();
    if page_size is null or page_size not between 1 and 100
       or (cursor_epoch is null) <> (cursor_generation is null)
       or (after_minor is null) <> (after_id is null)
       or (after_id is not null and (cursor_generation is null or after_minor < 1
           or lts_automated_points.valid_id(after_id) is not true)) then
        raise exception 'invalid snapshot leaderboard page';
    end if;
    published := visible_cut(expected_scope, minimum_epoch);
    if published.generation is null then return '{"status":"unavailable","earned":false}'; end if;
    if cursor_generation is not null and (cursor_epoch, cursor_generation) <> (published.epoch, published.generation) then
        return '{"status":"stale_cursor","earned":false}';
    end if;
    select coalesce(jsonb_agg(to_jsonb(page) order by amount_minor desc, beneficiary_id desc), '[]'::jsonb)
    into items from (
        select beneficiary_id, amount_minor from totals where generation = published.generation
        and (amount_minor, beneficiary_id) < (coalesce(after_minor, 9223372036854775807), coalesce(after_id, '~') collate "C")
        order by amount_minor desc, beneficiary_id desc limit page_size
    ) page;
    return jsonb_build_object('status', 'available', 'earned', false, 'generation', published.generation,
        'epoch', published.epoch, 'validUntil', published.valid_until, 'items', items);
end $$;

create function lts_recognition_snapshot.beneficiary_profile(expected_scope text, minimum_epoch bigint,
    actor text, cursor_epoch bigint, cursor_generation bigint, before_sequence bigint, page_size integer)
returns jsonb language plpgsql stable security definer set search_path = pg_catalog, lts_recognition_snapshot as $$
declare published pointer; total bigint; items jsonb;
begin
    perform lts_automated_points.require_shadow();
    if page_size is null or page_size not between 1 and 100 or lts_automated_points.valid_id(actor) is not true
       or (cursor_epoch is null) <> (cursor_generation is null)
       or (before_sequence is not null and (before_sequence < 1 or cursor_generation is null)) then
        raise exception 'invalid snapshot contributor page';
    end if;
    published := visible_cut(expected_scope, minimum_epoch);
    if published.generation is null then return '{"status":"unavailable","earned":false}'; end if;
    if cursor_generation is not null and (cursor_epoch, cursor_generation) <> (published.epoch, published.generation) then
        return '{"status":"stale_cursor","earned":false}';
    end if;
    select amount_minor into total from totals where generation = published.generation and beneficiary_id = actor;
    select coalesce(jsonb_agg(to_jsonb(page) order by movement_sequence desc), '[]'::jsonb)
    into items from (
        select movement_sequence, delta_minor from activity where generation = published.generation
        and beneficiary_id = actor and movement_sequence <= coalesce(before_sequence - 1, 9223372036854775807)
        order by movement_sequence desc limit page_size
    ) page;
    return jsonb_build_object('status', 'available', 'earned', false, 'generation', published.generation,
        'epoch', published.epoch, 'validUntil', published.valid_until, 'totalMinor', coalesce(total, 0), 'items', items);
end $$;

revoke all on all functions in schema lts_recognition_snapshot from public;
grant usage on schema lts_recognition_snapshot to lts_recognition_snapshot_builder, lts_recognition_snapshot_reconciler,
    lts_recognition_snapshot_publisher, lts_recognition_snapshot_reader, lts_recognition_snapshot_custodian;
grant execute on function lts_recognition_snapshot.advance_epoch(text, bigint, text) to lts_recognition_snapshot_custodian;
grant execute on function lts_recognition_snapshot.prepare_cut(bigint, text, text) to lts_recognition_snapshot_builder;
grant execute on function lts_recognition_snapshot.certify_cut(bigint, bigint, text, text, text, text)
    to lts_recognition_snapshot_reconciler;
grant execute on function lts_recognition_snapshot.report_integrity_failure(bigint, text)
    to lts_recognition_snapshot_reconciler;
grant execute on function lts_recognition_snapshot.reconciliation_source(bigint) to lts_recognition_snapshot_reconciler;
grant select on lts_recognition_snapshot.cuts, lts_recognition_snapshot.members,
    lts_recognition_snapshot.activity, lts_recognition_snapshot.totals to lts_recognition_snapshot_reconciler;
grant execute on function lts_recognition_snapshot.publish_cut(bigint, text, text, timestamptz)
    to lts_recognition_snapshot_publisher;
grant execute on function lts_recognition_snapshot.leaderboard(text, bigint, bigint, bigint, bigint, text, integer),
    lts_recognition_snapshot.beneficiary_profile(text, bigint, text, bigint, bigint, bigint, integer)
    to lts_recognition_snapshot_reader;
commit;
