-- Local qualification on top of 030. Values are hypothetical, never earned.
begin;

select lts_automated_points.require_shadow();

create schema lts_recognition_projection;
revoke all on schema lts_recognition_projection from public;
create role lts_recognition_projector nologin;
create role lts_recognition_projection_reader nologin;
create role lts_recognition_publisher nologin;

create table lts_recognition_projection.outbox (
    movement_sequence bigint primary key,
    movement_digest text not null unique references lts_automated_points.movements (digest),
    recorded_at timestamptz not null default clock_timestamp(),
    projected_at timestamptz
);
create index on lts_recognition_projection.outbox (movement_sequence) where projected_at is null;

create table lts_recognition_projection.beneficiary_activity (
    beneficiary_id text collate "C" not null,
    movement_sequence bigint not null references lts_recognition_projection.outbox (movement_sequence),
    delta_minor bigint not null,
    primary key (beneficiary_id, movement_sequence)
);

create table lts_recognition_projection.beneficiary_totals (
    beneficiary_id text collate "C" primary key,
    amount_minor bigint not null
);
create index on lts_recognition_projection.beneficiary_totals (amount_minor desc, beneficiary_id desc)
    where amount_minor > 0;

create table lts_recognition_projection.publication (
    singleton boolean primary key check (singleton),
    withdrawn boolean not null,
    revision bigint not null
);
insert into lts_recognition_projection.publication values (true, true, 0);

create table lts_recognition_projection.projection_checkpoint (
    singleton boolean primary key check (singleton),
    revision bigint not null
);
insert into lts_recognition_projection.projection_checkpoint values (true, 0);

create function lts_recognition_projection.enqueue_movement() returns trigger
language plpgsql security definer set search_path = pg_catalog, lts_recognition_projection as $$
begin
    insert into outbox (movement_sequence, movement_digest) values (new.sequence, new.digest);
    return new;
end $$;

-- A local qualification install starts empty. Recovery must use the exact restored journal,
-- recover missing outbox rows and reconcile before publication. No silent source omission.
lock table lts_automated_points.movements in share row exclusive mode;
do $$
begin
    if exists (select from lts_automated_points.movements) then
        raise exception 'qualification movements must start empty';
    end if;
end $$;
create trigger lts_recognition_projection_event after insert on lts_automated_points.movements
    for each row execute function lts_recognition_projection.enqueue_movement();

create function lts_recognition_projection.apply_batch(batch_size integer) returns jsonb
language plpgsql security definer set search_path = pg_catalog, lts_recognition_projection as $$
declare
    processed integer;
    shares integer;
    missing_movement boolean;
    minimum_total bigint;
begin
    perform lts_automated_points.require_shadow();
    if batch_size is null or batch_size not between 1 and 500 then
        raise exception 'projection batch size must be between 1 and 500';
    end if;
    -- One writer updates the projection; ordinary journal transactions never take this lock.
    if not pg_try_advisory_xact_lock(270306, 1) then
        return '{"status":"busy","projected":0,"earned":false}';
    end if;
    with batch as materialized (
        select movement_sequence, movement_digest from outbox
        where projected_at is null order by movement_sequence limit batch_size
    ), deltas as materialized (
        select d.beneficiary_id, b.movement_sequence, d.delta_minor
        from batch b
        join lts_automated_points.movements m on (m.sequence, m.digest) = (b.movement_sequence, b.movement_digest)
        join lts_automated_points.movement_deltas d on d.movement_digest = b.movement_digest
    ), activity as (
        insert into beneficiary_activity
        select beneficiary_id, movement_sequence, delta_minor from deltas
        where delta_minor <> 0 returning movement_sequence
    ), totals as (
        insert into beneficiary_totals (beneficiary_id, amount_minor)
        select beneficiary_id, sum(delta_minor)::bigint from deltas group by beneficiary_id having sum(delta_minor) <> 0
        on conflict (beneficiary_id) do update
        set amount_minor = beneficiary_totals.amount_minor + excluded.amount_minor
        returning amount_minor
    ), done as (
        update outbox o set projected_at = clock_timestamp() from batch b
        where o.movement_sequence = b.movement_sequence returning o.movement_sequence
    )
    select (select count(*) from done), (select count(*) from activity),
        exists (select from batch b where not exists (select from deltas d where d.movement_sequence = b.movement_sequence)),
        (select min(amount_minor) from totals)
    into processed, shares, missing_movement, minimum_total;
    if missing_movement or minimum_total < 0 then
        raise exception 'projection delta missing or balance negative';
    end if;
    if processed > 0 then
        update projection_checkpoint set revision = revision + 1 where singleton;
    end if;
    return jsonb_build_object('status', 'ok', 'projected', processed, 'shares', shares, 'earned', false);
end $$;

create function lts_recognition_projection.set_withdrawn(value boolean) returns boolean
language plpgsql security definer set search_path = pg_catalog, lts_recognition_projection as $$
begin
    perform lts_automated_points.require_shadow();
    if value is null then raise exception 'withdrawal state must be explicit'; end if;
    -- Withdrawals do not contend with projector transactions or their checkpoint row.
    if not value then
        if not pg_try_advisory_xact_lock(270306, 1) or exists (select from outbox where projected_at is null) then
            return false;
        end if;
    end if;
    update publication set withdrawn = value, revision = revision + 1 where singleton and withdrawn <> value;
    return true;
end $$;

create function lts_recognition_projection.leaderboard(after_minor bigint, after_id text, page_size integer)
returns jsonb language plpgsql stable security definer set search_path = pg_catalog, lts_recognition_projection as $$
declare
    publication_revision bigint;
    items jsonb;
begin
    perform lts_automated_points.require_shadow();
    if page_size is null or page_size not between 1 and 100
       or (after_minor is null) <> (after_id is null)
       or (after_id is not null and (not lts_automated_points.valid_id(after_id) or after_minor < 1)) then
        raise exception 'invalid leaderboard page';
    end if;
    select revision into publication_revision from publication where singleton and not withdrawn;
    if publication_revision is null or exists (select from outbox where projected_at is null) then
        return '{"status":"unavailable","earned":false}';
    end if;
    select coalesce(jsonb_agg(to_jsonb(page) order by amount_minor desc, beneficiary_id desc), '[]'::jsonb)
    into items from (
        select beneficiary_id, amount_minor from beneficiary_totals
        where amount_minor > 0 and (amount_minor, beneficiary_id) <
            (coalesce(after_minor, 9223372036854775807), coalesce(after_id, '~') collate "C")
        order by amount_minor desc, beneficiary_id desc limit page_size
    ) page;
    return jsonb_build_object('status', 'available', 'revision', publication_revision, 'items', items, 'earned', false,
        'projectionRevision', (select revision from projection_checkpoint where singleton));
end $$;

create function lts_recognition_projection.beneficiary_profile(actor text, before_sequence bigint, page_size integer)
returns jsonb language plpgsql stable security definer set search_path = pg_catalog, lts_recognition_projection as $$
declare
    publication_revision bigint;
    total bigint;
    items jsonb;
begin
    perform lts_automated_points.require_shadow();
    if page_size is null or page_size not between 1 and 100
       or lts_automated_points.valid_id(actor) is not true or before_sequence < 1 then
        raise exception 'invalid beneficiary page';
    end if;
    select revision into publication_revision from publication where singleton and not withdrawn;
    if publication_revision is null or exists (select from outbox where projected_at is null) then
        return '{"status":"unavailable","earned":false}';
    end if;
    select amount_minor into total from beneficiary_totals where beneficiary_id = actor;
    select coalesce(jsonb_agg(to_jsonb(page) order by movement_sequence desc), '[]'::jsonb) into items
    from (
        select movement_sequence, delta_minor from beneficiary_activity
        where beneficiary_id = actor and movement_sequence < coalesce(before_sequence, 9223372036854775807)
        order by movement_sequence desc limit page_size
    ) page;
    return jsonb_build_object('status', 'available', 'revision', publication_revision, 'totalMinor', coalesce(total, 0),
        'items', items, 'earned', false, 'projectionRevision', (select revision from projection_checkpoint where singleton));
end $$;

revoke all on all functions in schema lts_recognition_projection from public;
grant usage on schema lts_recognition_projection to lts_recognition_projector, lts_recognition_projection_reader, lts_recognition_publisher;
grant execute on function lts_recognition_projection.apply_batch(integer) to lts_recognition_projector;
grant execute on function lts_recognition_projection.set_withdrawn(boolean) to lts_recognition_publisher;
grant execute on function lts_recognition_projection.leaderboard(bigint, text, integer),
    lts_recognition_projection.beneficiary_profile(text, bigint, integer) to lts_recognition_projection_reader;

commit;
