-- Disposable shadow qualification. 030 through 033 remain unchanged.
begin;
select lts_automated_points.require_shadow();
lock table lts_automated_points.movements, lts_recognition_projection.outbox in share row exclusive mode;
do $$
begin
    if exists (select from lts_automated_points.movements)
       or exists (select from lts_recognition_projection.outbox)
       or exists (select from lts_recognition_projection.projection_checkpoint where revision <> 0) then
        raise exception 'incremental publication requires a fresh shadow projection';
    end if;
end $$;

create schema lts_recognition_delta;
revoke all on schema lts_recognition_delta from public;

-- One event per movement when the existing projector commits its revision. Journal
-- inserts never invoke this trigger. A late commit joins whichever revision applies it.
create table lts_recognition_delta.revisions (
    revision bigint primary key,
    movement_count bigint not null check (movement_count > 0)
);
create table lts_recognition_delta.events (
    revision bigint not null references lts_recognition_delta.revisions,
    movement_sequence bigint primary key,
    movement_digest text not null unique
);
create index on lts_recognition_delta.events (revision, movement_sequence);

create function lts_recognition_delta.track_revision() returns trigger
language plpgsql security definer set search_path = pg_catalog, lts_recognition_delta as $$
declare projected bigint; next_revision bigint;
begin
    if exists (select from prior p join changed c using (movement_sequence)
        where p.movement_digest <> c.movement_digest
           or (p.projected_at is not null and c.projected_at is distinct from p.projected_at)) then
        raise exception 'completed projection membership is immutable';
    end if;
    select count(*) into projected from prior p join changed c using (movement_sequence)
        where p.projected_at is null and c.projected_at is not null;
    if projected = 0 then return null; end if;
    select revision + 1 into strict next_revision from lts_recognition_projection.projection_checkpoint where singleton;
    insert into revisions values (next_revision, projected);
    insert into events
        select next_revision, c.movement_sequence, c.movement_digest
        from prior p join changed c using (movement_sequence)
        where p.projected_at is null and c.projected_at is not null;
    return null;
end $$;
create trigger recognition_delta_track_revision after update on lts_recognition_projection.outbox
    referencing old table as prior new table as changed for each statement execute function lts_recognition_delta.track_revision();

create function lts_recognition_delta.keep_outbox() returns trigger
language plpgsql set search_path = pg_catalog, lts_recognition_delta as $$
begin
    raise exception 'outbox retention is required by incremental publication';
end $$;
create trigger recognition_delta_keep_outbox before delete or truncate on lts_recognition_projection.outbox
    for each statement execute function lts_recognition_delta.keep_outbox();

create function lts_recognition_delta.atomic_membership_available() returns boolean
language sql stable set search_path = pg_catalog, lts_recognition_delta as $$
    select current_setting('session_replication_role') = 'origin' and (
        select count(*) = 3 from pg_trigger where not tgisinternal and tgenabled in ('O', 'A') and (
            (tgrelid = 'lts_automated_points.movements'::regclass
                and tgname = 'lts_recognition_projection_event'
                and tgfoid = 'lts_recognition_projection.enqueue_movement()'::regprocedure)
            or (tgrelid = 'lts_recognition_projection.outbox'::regclass and (
                (tgname = 'recognition_delta_track_revision' and tgfoid = 'track_revision()'::regprocedure)
                or (tgname = 'recognition_delta_keep_outbox' and tgfoid = 'keep_outbox()'::regprocedure)
            ))
        )
    )
$$;

-- Full evidence census once per epoch and through the independent auditor. A
-- normal incremental refresh relies on the enforced enqueue/retention invariant.
create function lts_recognition_delta.exact_coverage() returns boolean
language sql stable set search_path = pg_catalog, lts_recognition_delta as $$
    select not exists (
        select from lts_automated_points.movements m
        full join lts_recognition_projection.outbox o
          on (m.sequence, m.digest) = (o.movement_sequence, o.movement_digest)
        where m.sequence is null or o.movement_sequence is null
    )
$$;

create table lts_recognition_delta.cuts (
    generation bigint generated always as identity primary key,
    epoch bigint not null,
    scope_digest text not null,
    policy_digest text not null,
    base_generation bigint references lts_recognition_delta.cuts,
    base_revision bigint not null,
    through_revision bigint not null,
    captured_at timestamptz not null,
    new_count bigint not null,
    member_count bigint not null,
    delta_digest text not null,
    member_digest text not null
);
create table lts_recognition_delta.receipts (
    generation bigint primary key references lts_recognition_delta.cuts,
    activity_digest text not null,
    evidence_digest text not null
);
create table lts_recognition_delta.pointer (
    singleton boolean primary key check (singleton),
    epoch bigint not null check (epoch >= 1),
    scope_digest text,
    generation bigint references lts_recognition_delta.receipts,
    valid_until timestamptz,
    authority_digest text
);
insert into lts_recognition_delta.pointer values (true, 1, null, null, null, null);
create table lts_recognition_delta.controls (
    epoch bigint primary key,
    scope_digest text,
    evidence_digest text not null,
    integrity_cut bigint references lts_recognition_delta.cuts,
    recorded_at timestamptz not null default clock_timestamp()
);

create function lts_recognition_delta.audit_coverage(expected_epoch bigint, expected_scope text, evidence text)
returns text language plpgsql security definer set search_path = pg_catalog, lts_recognition_delta as $$
declare next_epoch bigint;
begin
    perform lts_automated_points.require_shadow();
    if not lts_recognition_snapshot.is_digest(evidence) then raise exception 'expected exact coverage evidence digest'; end if;
    if not exists (select from pointer where singleton and epoch = expected_epoch and scope_digest = expected_scope) then
        return 'stale_scope';
    end if;
    if atomic_membership_available() and exact_coverage() then return 'complete'; end if;
    update pointer set epoch = epoch + 1, generation = null, scope_digest = null, valid_until = null, authority_digest = null
        where singleton and epoch = expected_epoch and scope_digest = expected_scope returning epoch into next_epoch;
    if not found then return 'stale_scope'; end if;
    insert into controls(epoch, evidence_digest) values (next_epoch, evidence);
    return 'withdrawn';
end $$;

-- Existing published activity is append-only within an epoch. Totals are precomputed
-- and changed only for touched beneficiaries. Readers see these and the pointer
-- at one MVCC instant. Old-generation cursors restart, so no complete copy is needed.
create table lts_recognition_delta.activity (
    epoch bigint not null,
    beneficiary_id text collate "C" not null,
    movement_sequence bigint not null references lts_recognition_delta.events,
    delta_minor bigint not null check (delta_minor <> 0),
    primary key (epoch, beneficiary_id, movement_sequence)
);
create table lts_recognition_delta.totals (
    epoch bigint not null,
    beneficiary_id text collate "C" not null,
    amount_minor bigint not null check (amount_minor > 0),
    primary key (epoch, beneficiary_id)
);
create index on lts_recognition_delta.totals (epoch, amount_minor desc, beneficiary_id desc);

create table lts_recognition_delta.retirement (
    recorded_at timestamptz not null default clock_timestamp(),
    retired_epoch bigint not null,
    evidence_digest text not null,
    activity_rows integer not null,
    total_rows integer not null
);

-- A custodian can delete only old derived rows after an authorized retention floor.
-- Immutable movements, revision membership, cut metadata and receipts stay intact.
create function lts_recognition_delta.retire_derived(target_epoch bigint, retired_before timestamptz,
    batch_size integer, evidence text)
returns jsonb language plpgsql security definer set search_path = pg_catalog, lts_recognition_delta as $$
declare retired_at timestamptz; activity_rows integer; total_rows integer;
begin
    perform lts_automated_points.require_shadow();
    if batch_size is null or batch_size not between 1 and 1000 or retired_before is null
       or not isfinite(retired_before) or retired_before > statement_timestamp()
       or not lts_recognition_snapshot.is_digest(evidence) then raise exception 'invalid retirement authority'; end if;
    select c.recorded_at into retired_at from controls c join pointer p on p.singleton
        where c.epoch > target_epoch and c.epoch <= p.epoch order by c.epoch limit 1;
    if retired_at is null or retired_at >= retired_before then
        return '{"status":"held","activityRows":0,"totalRows":0,"earned":false}';
    end if;
    delete from activity where ctid in (
        select ctid from activity where epoch = target_epoch order by beneficiary_id, movement_sequence
        limit batch_size for update skip locked
    );
    get diagnostics activity_rows = row_count;
    delete from totals where ctid in (
        select ctid from totals where epoch = target_epoch order by beneficiary_id
        limit (batch_size - activity_rows) for update skip locked
    );
    get diagnostics total_rows = row_count;
    if activity_rows + total_rows > 0 then
        insert into retirement(retired_epoch, evidence_digest, activity_rows, total_rows)
        values (target_epoch, evidence, activity_rows, total_rows);
    end if;
    return jsonb_build_object('status', 'retired_batch', 'activityRows', activity_rows, 'totalRows', total_rows, 'earned', false);
end $$;

create function lts_recognition_delta.prepare_cut(expected_epoch bigint, expected_scope text, expected_policy text)
returns jsonb language plpgsql security definer set search_path = pg_catalog, lts_recognition_delta as $$
declare reply jsonb;
begin
    perform lts_automated_points.require_shadow();
    if expected_epoch is null or expected_epoch < 1 or not lts_recognition_snapshot.is_digest(expected_scope)
       or not lts_recognition_snapshot.is_digest(expected_policy) then raise exception 'invalid cut binding'; end if;
    with scope as materialized (
        select p.epoch, p.generation, coalesce(b.through_revision, 0) as base_revision,
            coalesce(b.member_count, 0) as base_count, b.member_digest as base_digest, pc.revision
        from pointer p
        left join cuts b on b.generation = p.generation
        cross join lts_recognition_projection.projection_checkpoint pc
        where p.singleton and pc.singleton and p.epoch = expected_epoch and p.scope_digest = expected_scope
          and (b.generation is null or b.policy_digest = expected_policy)
          and exists (select from lts_automated_points.policies where digest = expected_policy)
          and not exists (select from lts_recognition_projection.outbox where projected_at is null)
          and atomic_membership_available()
          and case when b.generation is null then exact_coverage() else true end
    ), bounds as materialized (
        select s.*, count(r.revision) as revisions, coalesce(sum(r.movement_count), 0)::bigint as expected
        from scope s left join revisions r on r.revision > s.base_revision and r.revision <= s.revision
        group by s.epoch, s.generation, s.base_revision, s.base_count, s.base_digest, s.revision
    ), delta_members as materialized (
        select e.movement_sequence, e.movement_digest
        from bounds b join events e on e.revision > b.base_revision and e.revision <= b.revision
        where b.expected between 1 and 1000000
    ), selected as materialized (
        select e.movement_sequence, e.movement_digest, facts.observed_policy
        from delta_members e cross join lateral (
            select v.facts->>'policyDigest' as observed_policy
            from lts_recognition_projection.outbox o
            join lts_automated_points.movements m on (m.sequence, m.digest) = (o.movement_sequence, o.movement_digest)
            join lts_automated_points.valuations v on v.digest = m.valuation_digest
            where (o.movement_sequence, o.movement_digest) = (e.movement_sequence, e.movement_digest)
            offset 0
        ) facts
    ), manifest as (
        select count(*) as count, coalesce(bool_and(observed_policy is not distinct from expected_policy), true) as matches,
            encode(sha256(convert_to(coalesce(string_agg(
                movement_sequence::text || ':' || movement_digest || chr(10), '' order by movement_sequence), ''), 'UTF8')), 'hex') as digest
        from selected
    ), cut as (
        insert into cuts(epoch, scope_digest, policy_digest, base_generation, base_revision, through_revision,
                         captured_at, new_count, member_count, delta_digest, member_digest)
        select b.epoch, expected_scope, expected_policy, b.generation, b.base_revision, b.revision, statement_timestamp(),
            m.count, b.base_count + m.count, m.digest,
            case when b.base_digest is null then m.digest
                 when m.count = 0 then b.base_digest
                 else encode(sha256(convert_to(b.base_digest || ':' || m.count::text || ':' || m.digest, 'UTF8')), 'hex')
            end
        from bounds b cross join manifest m
        where m.matches and b.revisions = b.revision - b.base_revision and m.count = b.expected
        returning *
    )
    select jsonb_build_object('status', 'prepared', 'earned', false, 'cut', to_jsonb(cut)) into reply from cut;
    return coalesce(reply, '{"status":"cut_incomplete_or_scope_changed","earned":false}'::jsonb);
end $$;

-- The reviewer can derive any affected work's complete chain from authoritative
-- movement bytes. The cut's exact settled membership commits independently.
create function lts_recognition_delta.reconciliation_source(target bigint)
returns setof jsonb language plpgsql stable security definer set search_path = pg_catalog, lts_recognition_delta as $$
begin
    perform lts_automated_points.require_shadow();
    return query
    with changes as materialized (
        select e.movement_sequence
        from cuts c join events e on e.revision > c.base_revision and e.revision <= c.through_revision
        where c.generation = target
    ), works as (
        select distinct m.work_id, m.purpose_id
        from changes d join lts_automated_points.movements m on m.sequence = d.movement_sequence
    )
    select jsonb_build_object(
        'sequence', m.sequence, 'movement_digest', m.digest, 'work_id', m.work_id,
        'purpose_id', m.purpose_id, 'previous_movement_digest', m.previous_movement_digest,
        'valuation_digest', v.digest, 'payload', v.payload, 'scorer_previous', v.previous_movement_digest,
        'authorization', to_jsonb(a), 'expiry_passed_at_recording', a.expires_at <= o.recorded_at,
        'member_of_delta', d.movement_sequence is not null)
    from works w
    join lts_automated_points.movements m on (m.work_id, m.purpose_id) = (w.work_id, w.purpose_id)
    join events e on e.movement_sequence = m.sequence
    join cuts c on c.generation = target and e.revision <= c.through_revision
    join lts_automated_points.valuations v on v.digest = m.valuation_digest
    join lts_automated_points.authorizations a on a.id = m.authorization_id
    join lts_recognition_projection.outbox o on (o.movement_sequence, o.movement_digest) = (m.sequence, m.digest)
    left join changes d on d.movement_sequence = m.sequence
    order by m.sequence;
end $$;

-- Compute credit movements using the existing immutable 030 movement-delta view.
create function lts_recognition_delta.reconciliation_activity(target bigint)
returns table (movement_sequence bigint, beneficiary_id text, delta_minor bigint)
language plpgsql stable security definer set search_path = pg_catalog, lts_recognition_delta as $$
begin
    perform lts_automated_points.require_shadow();
    return query select e.movement_sequence, a.beneficiary_id, a.delta_minor
    from cuts c
    join events e on e.revision > c.base_revision and e.revision <= c.through_revision
    join lts_automated_points.movement_deltas a on a.movement_digest = e.movement_digest
    where c.generation = target and a.delta_minor <> 0;
end $$;

create function lts_recognition_delta.certify_cut(target bigint, expected_count bigint, expected_members text,
    expected_scope text, expected_policy text, expected_activity text, evidence text)
returns boolean language plpgsql security definer set search_path = pg_catalog, lts_recognition_delta as $$
begin
    perform lts_automated_points.require_shadow();
    if not lts_recognition_snapshot.is_digest(evidence) or not lts_recognition_snapshot.is_digest(expected_activity) or not exists (
        select from cuts where generation = target and member_count = expected_count
        and member_digest = expected_members and scope_digest = expected_scope and policy_digest = expected_policy
    ) then return false; end if;
    insert into receipts(generation, activity_digest, evidence_digest)
        values (target, expected_activity, evidence) on conflict (generation) do nothing;
    return exists (select from receipts where generation = target and activity_digest = expected_activity
                   and evidence_digest = evidence);
end $$;

create function lts_recognition_delta.publish_cut(target bigint, expected_evidence text,
    authority text, expires_at timestamptz)
returns boolean language plpgsql security definer set search_path = pg_catalog, lts_recognition_delta as $$
declare planned cuts; expected_activity text; applied_activity text;
begin
    perform lts_automated_points.require_shadow();
    if not lts_recognition_snapshot.is_digest(authority) or expires_at is null or not isfinite(expires_at)
       or expires_at <= clock_timestamp() then return false; end if;
    select c.* into planned from cuts c join receipts r using (generation) join pointer p on p.singleton
        where c.generation = target and c.epoch = p.epoch and c.scope_digest = p.scope_digest
          and c.base_generation is not distinct from p.generation
          and (p.generation is null or c.generation > p.generation)
          and r.evidence_digest = expected_evidence and expires_at <= c.captured_at + interval '5 minutes'
        for update of p;
    if not found then return false; end if;
    select activity_digest into strict expected_activity from receipts where generation = target;
    with changes as (
        insert into activity(epoch, beneficiary_id, movement_sequence, delta_minor)
        select planned.epoch, a.beneficiary_id, a.movement_sequence, a.delta_minor
        from reconciliation_activity(target) a returning movement_sequence, beneficiary_id, delta_minor
    ), next_totals as materialized (
        select d.beneficiary_id, coalesce(t.amount_minor, 0) + sum(d.delta_minor)::bigint as amount_minor
        from changes d left join totals t on t.epoch = planned.epoch and d.beneficiary_id = t.beneficiary_id
        group by d.beneficiary_id, t.amount_minor
    ), remove_zero as (
        delete from totals t using next_totals n
        where t.epoch = planned.epoch and t.beneficiary_id = n.beneficiary_id and n.amount_minor = 0
    ), upsert_totals as (
        insert into totals(epoch, beneficiary_id, amount_minor)
            select planned.epoch, beneficiary_id, amount_minor from next_totals where amount_minor <> 0
            on conflict (epoch, beneficiary_id) do update set amount_minor = excluded.amount_minor
    )
    select encode(sha256(convert_to(coalesce(string_agg(
        movement_sequence::text || ':' || beneficiary_id || ':' || delta_minor::text || chr(10), ''
        order by movement_sequence, beneficiary_id), ''), 'UTF8')), 'hex') into applied_activity from changes;
    if applied_activity <> expected_activity then raise exception 'certified publication activity changed'; end if;
    if expires_at <= clock_timestamp() then raise exception 'cut authority expired during publication'; end if;
    update pointer set generation = target, valid_until = expires_at, authority_digest = authority where singleton;
    return true;
end $$;

create function lts_recognition_delta.advance_epoch(next_scope text, minimum_epoch bigint, evidence text)
returns bigint language plpgsql security definer set search_path = pg_catalog, lts_recognition_delta as $$
declare next_epoch bigint;
begin
    perform lts_automated_points.require_shadow();
    if minimum_epoch is null or minimum_epoch < 1 or not lts_recognition_snapshot.is_digest(evidence)
       or (next_scope is not null and not lts_recognition_snapshot.is_digest(next_scope)) then
        raise exception 'expected exact scope, epoch floor and custody evidence';
    end if;
    update pointer set epoch = greatest(epoch + 1, minimum_epoch), scope_digest = next_scope,
        generation = null, valid_until = null, authority_digest = null
        where singleton returning epoch into next_epoch;
    insert into controls(epoch, scope_digest, evidence_digest) values (next_epoch, next_scope, evidence);
    return next_epoch;
end $$;


create function lts_recognition_delta.report_integrity_failure(target bigint, evidence text)
returns bigint language plpgsql security definer set search_path = pg_catalog, lts_recognition_delta as $$
declare next_epoch bigint;
begin
    perform lts_automated_points.require_shadow();
    if not lts_recognition_snapshot.is_digest(evidence) then raise exception 'expected integrity issue evidence digest'; end if;
    update pointer p set epoch = p.epoch + 1, scope_digest = null,
        generation = null, valid_until = null, authority_digest = null
    from cuts c where p.singleton and c.generation = target and p.epoch = c.epoch and p.scope_digest = c.scope_digest
    returning p.epoch into next_epoch;
    if not found then return null; end if;
    insert into controls(epoch, evidence_digest, integrity_cut) values (next_epoch, evidence, target);
    return next_epoch;
end $$;


create function lts_recognition_delta.visible_cut(expected_scope text, minimum_epoch bigint)
returns lts_recognition_delta.pointer
language sql stable set search_path = pg_catalog, lts_recognition_delta as $$
    select p from pointer p where p.singleton and p.scope_digest = expected_scope
      and minimum_epoch >= 1 and p.epoch >= minimum_epoch
      and p.generation is not null and p.valid_until > statement_timestamp()
      and atomic_membership_available()
$$;

create function lts_recognition_delta.leaderboard(expected_scope text, minimum_epoch bigint,
    cursor_epoch bigint, cursor_generation bigint, after_minor bigint, after_id text, page_size integer)
returns jsonb language plpgsql stable security definer set search_path = pg_catalog, lts_recognition_delta as $$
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
        select beneficiary_id, amount_minor from totals where epoch = published.epoch
        and (amount_minor, beneficiary_id) < (coalesce(after_minor, 9223372036854775807), coalesce(after_id, '~') collate "C")
        order by amount_minor desc, beneficiary_id desc limit page_size
    ) page;
    return jsonb_build_object('status', 'available', 'earned', false, 'generation', published.generation,
        'epoch', published.epoch, 'validUntil', published.valid_until, 'items', items);
end $$;

create function lts_recognition_delta.beneficiary_profile(expected_scope text, minimum_epoch bigint,
    actor text, cursor_epoch bigint, cursor_generation bigint, before_sequence bigint, page_size integer)
returns jsonb language plpgsql stable security definer set search_path = pg_catalog, lts_recognition_delta as $$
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
    select amount_minor into total from totals where epoch = published.epoch and beneficiary_id = actor;
    select coalesce(jsonb_agg(to_jsonb(page) order by movement_sequence desc), '[]'::jsonb)
    into items from (
        select movement_sequence, delta_minor from activity where epoch = published.epoch
        and beneficiary_id = actor and movement_sequence <= coalesce(before_sequence - 1, 9223372036854775807)
        order by movement_sequence desc limit page_size
    ) page;
    return jsonb_build_object('status', 'available', 'earned', false, 'generation', published.generation,
        'epoch', published.epoch, 'validUntil', published.valid_until, 'totalMinor', coalesce(total, 0), 'items', items);
end $$;

revoke all on all functions in schema lts_recognition_delta from public;
grant usage on schema lts_recognition_delta to lts_recognition_snapshot_builder, lts_recognition_snapshot_reconciler,
    lts_recognition_snapshot_publisher, lts_recognition_snapshot_reader, lts_recognition_snapshot_custodian;
grant execute on function lts_recognition_delta.advance_epoch(text, bigint, text) to lts_recognition_snapshot_custodian;
grant execute on function lts_recognition_delta.retire_derived(bigint, timestamptz, integer, text)
    to lts_recognition_snapshot_custodian;
grant execute on function lts_recognition_delta.prepare_cut(bigint, text, text) to lts_recognition_snapshot_builder;
grant execute on function lts_recognition_delta.certify_cut(bigint, bigint, text, text, text, text, text),
    lts_recognition_delta.report_integrity_failure(bigint, text), lts_recognition_delta.audit_coverage(bigint, text, text),
    lts_recognition_delta.reconciliation_source(bigint),
    lts_recognition_delta.reconciliation_activity(bigint) to lts_recognition_snapshot_reconciler;
grant select on lts_recognition_delta.cuts, lts_recognition_delta.revisions, lts_recognition_delta.events,
    lts_recognition_delta.activity, lts_recognition_delta.totals to lts_recognition_snapshot_reconciler;
grant execute on function lts_recognition_delta.publish_cut(bigint, text, text, timestamptz)
    to lts_recognition_snapshot_publisher;
grant execute on function lts_recognition_delta.leaderboard(text, bigint, bigint, bigint, bigint, text, integer),
    lts_recognition_delta.beneficiary_profile(text, bigint, text, bigint, bigint, bigint, integer)
    to lts_recognition_snapshot_reader;
commit;
