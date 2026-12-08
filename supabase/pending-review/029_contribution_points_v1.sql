-- Isolated supplemental shadow journal. This migration grants no access to the site.
begin;

create schema contribution_points_v1;
revoke all on schema contribution_points_v1 from public;

create table contribution_points_v1.events (
    position bigint generated always as identity primary key,
    id text not null unique,
    work_id text not null,
    basis text not null,
    kind text not null,
    command jsonb not null,
    acknowledgment jsonb not null
);
create index contribution_event_scope on contribution_points_v1.events (work_id, basis, kind, position desc);
create index contribution_event_history on contribution_points_v1.events (work_id, basis, position);

create table contribution_points_v1.identities (
    basis text not null,
    identity text not null,
    work_id text not null,
    primary key (basis, identity)
);

create table contribution_points_v1.pools (
    work_id text not null,
    basis text not null,
    id text not null unique references contribution_points_v1.events (id),
    original_amount bigint not null check (original_amount > 0),
    primary key (work_id, basis)
);

create table contribution_points_v1.entitlements (
    work_id text not null,
    basis text not null,
    beneficiary text not null,
    original_amount bigint not null check (original_amount >= 0),
    primary key (work_id, basis, beneficiary),
    foreign key (work_id, basis) references contribution_points_v1.pools (work_id, basis)
);
create index contribution_entitlement_beneficiary on contribution_points_v1.entitlements (beneficiary);

create table contribution_points_v1.controls (
    capability text primary key,
    paused boolean not null default false
);
insert into contribution_points_v1.controls (capability) values ('intake'), ('recognition'), ('accounting'), ('projection');

create table contribution_points_v1.outbox (
    id text primary key references contribution_points_v1.events (id),
    position bigint not null unique references contribution_points_v1.events (position),
    work_id text not null,
    basis text not null,
    recorded_at timestamptz not null default clock_timestamp(),
    projected_at timestamptz
);
create index contribution_outbox_waiting on contribution_points_v1.outbox (position) where projected_at is null;
create index contribution_outbox_scope on contribution_points_v1.outbox (work_id, basis, position) where projected_at is null;

create table contribution_points_v1.replay_checkpoints (
    stream text not null,
    work_id text not null,
    basis text not null,
    source_position bigint not null,
    primary key (stream, work_id, basis)
);
create table contribution_points_v1.replay_receipts (
    stream text not null,
    work_id text not null,
    basis text not null,
    source_position bigint not null,
    previous_position bigint not null,
    event_id text not null references contribution_points_v1.events (id),
    primary key (stream, work_id, basis, source_position),
    unique (stream, work_id, basis, event_id),
    check (source_position > previous_position and previous_position >= 0)
);

create table contribution_points_v1.projection_batches (
    id text primary key,
    batch_limit integer not null,
    acknowledgment jsonb not null
);
create table contribution_points_v1.projection_receipts (
    event_id text primary key references contribution_points_v1.outbox (id),
    batch_id text not null references contribution_points_v1.projection_batches (id) deferrable initially deferred
);
create table contribution_points_v1.projection_checkpoint (
    singleton boolean primary key default true check (singleton),
    processed_count bigint not null default 0,
    last_position bigint not null default 0
);
insert into contribution_points_v1.projection_checkpoint default values;

create table contribution_points_v1.projected_pools (
    work_id text not null,
    basis text not null,
    pool_id text not null references contribution_points_v1.pools (id),
    status text not null check (status in ('prepared_shadow','held_shadow','released_shadow')),
    primary key (work_id, basis)
);
create table contribution_points_v1.projected_entitlements (
    work_id text not null,
    basis text not null,
    beneficiary text not null,
    original_amount bigint not null check (original_amount >= 0),
    amount bigint not null check (amount >= 0),
    primary key (work_id, basis, beneficiary),
    foreign key (work_id, basis) references contribution_points_v1.projected_pools (work_id, basis)
);
create index contribution_projected_page on contribution_points_v1.projected_entitlements
    (beneficiary, work_id collate "C", basis collate "C");

create function contribution_points_v1.scoped_id(value text)
returns boolean language sql immutable strict as $$
    select value ~ '^[A-Za-z0-9][A-Za-z0-9_.:/@-]{0,255}$';
$$;

create function contribution_points_v1.positive_allocations(shares jsonb, total bigint)
returns boolean language plpgsql immutable as $$
begin
    if jsonb_typeof(shares) is distinct from 'object' or shares = '{}'::jsonb then return false; end if;
    return (
        select bool_and(contribution_points_v1.scoped_id(key) and jsonb_typeof(value) = 'number'
                         and value::text ~ '^[1-9][0-9]{0,15}$')
            and sum(case when jsonb_typeof(value) = 'number' then value::text::numeric else 0 end) = total
        from jsonb_each(shares)
    );
end;
$$;

create function contribution_points_v1.last_event(p_work text, p_basis text, kinds text[])
returns contribution_points_v1.events language sql stable set search_path = pg_catalog, contribution_points_v1 as $$
    select e.* from events e where e.work_id = p_work and e.basis = p_basis and e.kind = any(kinds)
    order by e.position desc limit 1;
$$;

create function contribution_points_v1.shadow_enabled()
returns boolean language sql stable as $$
    select current_database() = 'contribution_points_v1_shadow'
        and inet_server_addr() is null
        and current_setting('contribution_points_v1.mode', true) is not distinct from 'shadow';
$$;

create function contribution_points_v1.capability_enabled(p_capability text)
returns boolean language plpgsql set search_path = pg_catalog, contribution_points_v1 as $$
declare
    stopped boolean;
begin
    if not shadow_enabled() or (current_setting('contribution_points_v1.' || p_capability, true) is distinct from 'on') then
        return false;
    end if;
    select paused into stopped from controls where capability = p_capability for share;
    return stopped is false;
end;
$$;

create function contribution_points_v1.set_shadow_paused(p_capability text, p_paused boolean)
returns jsonb language plpgsql set search_path = pg_catalog, contribution_points_v1 as $$
begin
    if not shadow_enabled() then return '{"status":"disabled","mode":"shadow","earned":false}'; end if;
    update controls set paused = p_paused where capability = p_capability and p_paused is not null;
    if not found then raise exception 'invalid capability pause request'; end if;
    return jsonb_build_object('status', 'configured', 'capability', p_capability, 'paused', p_paused, 'mode', 'shadow', 'earned', false);
end;
$$;

create function contribution_points_v1.event_capability(p_kind text)
returns text language sql immutable strict as $$
    select case when p_kind in ('capture','adoption') then 'intake'
        when p_kind in ('alias','decision') then 'recognition' else 'accounting' end;
$$;

create function contribution_points_v1.apply_shadow(item jsonb)
returns jsonb language plpgsql set search_path = pg_catalog, contribution_points_v1 as $$
declare
    event_id text := item->>'id';
    event_kind text := item->>'kind';
    subject text := item->>'work_id';
    purpose text := item->>'basis';
    source_ref text := item->>'authority_ref';
    predecessor text := item->>'predecessor';
    work_digest text := item->>'work_digest';
    policy_digest text := item->>'policy_digest';
    blocked constant jsonb := '{"status":"awaiting_accounting_clearance","mode":"shadow","earned":false}';
    existing events;
    capture events;
    decision events;
    clearance events;
    permit events;
    transition events;
    movement events;
    latest_accepted_position bigint;
    required_heads jsonb;
    provided_heads jsonb;
    pool pools;
    identity_key text;
    amount bigint;
    deltas jsonb;
    current_shares jsonb;
    projected_shares jsonb;
    projected_amount numeric;
    shares jsonb;
    result text := 'recorded';
    acknowledgment jsonb;
    event_position bigint;
begin
    if not shadow_enabled() then
        return '{"status":"disabled","mode":"shadow","earned":false}';
    end if;
    if jsonb_typeof(item) is distinct from 'object' or octet_length(item::text) > 65536
       or jsonb_typeof(item->'id') is distinct from 'string' or jsonb_typeof(item->'work_id') is distinct from 'string'
       or jsonb_typeof(item->'basis') is distinct from 'string' or jsonb_typeof(item->'kind') is distinct from 'string'
       or scoped_id(event_id) is not true or scoped_id(subject) is not true or scoped_id(purpose) is not true
       or event_kind is null or event_kind not in ('capture','alias','adoption','decision','clearance','authorization','prepare','hold','release','adjust') then
        raise exception 'invalid contribution event';
    end if;

    -- Serialize a delivery ID across works, then serialize each canonical pool and its gates.
    perform pg_advisory_xact_lock(270291, hashtext(event_id));
    select * into existing from events where id = event_id;
    if found then
        if existing.command::text = item::text then return existing.acknowledgment; end if;
        return '{"status":"delivery_conflict","mode":"shadow","earned":false}';
    end if;
    if not capability_enabled(event_capability(event_kind)) then
        return '{"status":"disabled","mode":"shadow","earned":false}';
    end if;
    perform pg_advisory_xact_lock(270292, hashtext(subject || chr(31) || purpose));

    capture := last_event(subject, purpose, array['capture']);
    if event_kind <> 'capture' and capture.id is null then
        return '{"status":"awaiting_capture","mode":"shadow","earned":false}';
    end if;

    if event_kind = 'capture' then
        if (work_digest ~ '^[0-9a-f]{64}$') is not true or predecessor is distinct from capture.id then
            return '{"status":"capture_conflict","mode":"shadow","earned":false}';
        end if;
        -- A scope key can survive revisions even when the evidentiary digest changes.
        if capture.id is not null and item->>'scope_digest' is distinct from capture.command->>'scope_digest' then
            return '{"status":"capture_conflict","mode":"shadow","earned":false}';
        end if;
        if item ? 'scope_digest' and ((item->>'scope_digest') ~ '^[0-9a-f]{64}$') is not true then
            raise exception 'invalid scope digest';
        end if;
        foreach identity_key in array array['name:' || subject, 'digest:' || work_digest, 'scope:' || (item->>'scope_digest')] loop
            if identity_key is null then continue; end if;
            insert into identities values (purpose, identity_key, subject) on conflict do nothing;
            if not exists (select from identities where basis = purpose and identity = identity_key and work_id = subject) then
                raise exception 'duplicate work identity';
            end if;
        end loop;
        result := 'captured';
    elsif event_kind in ('alias', 'adoption') then
        if scoped_id(source_ref) is not true or work_digest is distinct from capture.command->>'work_digest' then
            raise exception 'invalid evidence binding';
        end if;
        if event_kind = 'alias' then
            if scoped_id(item->>'alias_key') is not true then raise exception 'invalid alias'; end if;
            identity_key := 'name:' || (item->>'alias_key');
            insert into identities values (purpose, identity_key, subject) on conflict do nothing;
            if not exists (select from identities where basis = purpose and identity = identity_key and work_id = subject) then
                raise exception 'duplicate work alias';
            end if;
        end if;
        result := 'evidence_recorded';
    else
        decision := last_event(subject, purpose, array['decision']);
        if event_kind = 'decision' then
            if scoped_id(source_ref) is not true or nullif(btrim(item->>'reason'), '') is null
               or (policy_digest ~ '^[0-9a-f]{64}$') is not true
               or coalesce(item->>'disposition', '') not in ('eligible','pending','attribution_only','disagreement','ineligible') then
                raise exception 'invalid recognition decision';
            end if;
            if item->>'disposition' = 'eligible' then
                if jsonb_typeof(item->'amount') is distinct from 'number' or (item->>'amount' ~ '^[1-9][0-9]{0,15}$') is not true then
                    raise exception 'invalid award amount';
                end if;
                amount := (item->>'amount')::bigint;
                if amount > 9007199254740991 or not positive_allocations(item->'allocations', amount)
                   or (amount not in (50,200,500,1000) and amount <= 1000)
                   or (amount >= 500 and (scoped_id(item->>'co_authority_ref') is not true or item->>'co_authority_ref' = source_ref))
                   or (amount > 1000 and (scoped_id(item->>'exception_authority_ref') is not true
                       or (item->>'exception_authority_ref') in (source_ref, item->>'co_authority_ref'))) then
                    raise exception 'invalid award approval';
                end if;
            end if;
            if predecessor is not null and not exists (
                select from events e where e.work_id = subject and e.basis = purpose and e.kind = 'decision' and e.id = predecessor
            ) then
                return '{"status":"unknown_decision_predecessor","mode":"shadow","earned":false}';
            end if;

            result := 'decision_recorded';
            if work_digest is distinct from capture.command->>'work_digest' or item->>'capture_id' is distinct from capture.id
               or predecessor is distinct from decision.id then
                result := 'decision_conflict';
            elsif decision.acknowledgment->>'status' = 'decision_conflict' then
                select coalesce(max(e.position), 0) into latest_accepted_position from events e
                where e.work_id = subject and e.basis = purpose and e.kind = 'decision'
                      and e.acknowledgment->>'status' = 'decision_recorded';
                select jsonb_agg(id order by id collate "C") into required_heads from events
                where work_id = subject and basis = purpose and kind = 'decision' and position >= latest_accepted_position;
                if jsonb_typeof(item->'resolves') = 'array' then
                    select jsonb_agg(head order by head collate "C") into provided_heads
                    from jsonb_array_elements_text(item->'resolves') as r(head);
                end if;
                if provided_heads is distinct from required_heads then
                    return jsonb_build_object('status', 'decision_resolution_required', 'mode', 'shadow',
                                              'earned', false, 'required_heads', required_heads);
                end if;
            end if;
        elsif event_kind in ('clearance','authorization','prepare','release','adjust') then
            if decision.id is null or decision.acknowledgment->>'status' <> 'decision_recorded'
               or decision.command->>'disposition' <> 'eligible'
               or decision.command->>'work_digest' is distinct from capture.command->>'work_digest'
               or decision.command->>'capture_id' is distinct from capture.id
               or item->>'decision_id' is distinct from decision.id
               or policy_digest is distinct from decision.command->>'policy_digest' then
                return blocked;
            end if;
        end if;

        if event_kind = 'clearance' then
            if scoped_id(source_ref) is not true or scoped_id(item->>'cutoff_ref') is not true
               or jsonb_typeof(item->'complete') is distinct from 'boolean'
               or coalesce(item->>'overlap', '') not in ('clear','unknown','existing','conflict') then
                raise exception 'invalid accounting clearance';
            end if;
            clearance := last_event(subject, purpose, array['clearance']);
            if predecessor is distinct from clearance.id then
                return '{"status":"clearance_conflict","mode":"shadow","earned":false}';
            end if;
            result := 'clearance_recorded';
        elsif event_kind = 'authorization' then
            if scoped_id(source_ref) is not true or scoped_id(item->>'execution_ref') is not true
               or jsonb_typeof(item->'enabled') is distinct from 'boolean' then
                raise exception 'invalid local execution authorization';
            end if;
            permit := last_event(subject, purpose, array['authorization']);
            if predecessor is distinct from permit.id then
                return '{"status":"authorization_conflict","mode":"shadow","earned":false}';
            end if;
            result := 'authorization_recorded';
        end if;

        if event_kind in ('prepare','release','adjust') then
            clearance := last_event(subject, purpose, array['clearance']);
            permit := last_event(subject, purpose, array['authorization']);
            if clearance.id is null or clearance.command->>'decision_id' is distinct from decision.id
               or clearance.id is distinct from item->>'clearance_id'
               or clearance.command->'complete' is distinct from 'true'::jsonb or clearance.command->>'overlap' <> 'clear'
               or permit.id is null or permit.command->>'decision_id' is distinct from decision.id
               or permit.id is distinct from item->>'authorization_id'
               or permit.command->>'execution_ref' is distinct from item->>'execution_ref'
               or permit.command->'enabled' is distinct from 'true'::jsonb then
                return blocked;
            end if;
        end if;

        if event_kind in ('prepare','hold','release','adjust') then
            select p.* into pool from pools p where p.work_id = subject and p.basis = purpose;
            if event_kind = 'prepare' then
                if pool.id is not null then
                    return '{"status":"pool_exists","mode":"shadow","earned":false}';
                end if;
                if item->'amount' is distinct from decision.command->'amount'
                   or item->'allocations' is distinct from decision.command->'allocations' then
                    return '{"status":"approval_binding_mismatch","mode":"shadow","earned":false}';
                end if;
                amount := (decision.command->>'amount')::bigint;
                shares := decision.command->'allocations';
                result := 'prepared_shadow';
            else
                movement := last_event(subject, purpose, array['prepare','hold','release','adjust']);
                transition := last_event(subject, purpose, array['prepare','hold','release']);
                if pool.id is null or item->>'pool_id' is distinct from pool.id or predecessor is distinct from movement.id then
                    return '{"status":"pool_state_conflict","mode":"shadow","earned":false}';
                end if;
                if scoped_id(source_ref) is not true or nullif(btrim(item->>'reason'), '') is null then
                    raise exception 'invalid accounting movement';
                end if;
                if event_kind = 'hold' then
                    if transition.kind = 'release' then
                        return '{"status":"already_released_shadow","mode":"shadow","earned":false}';
                    end if;
                    result := 'held_shadow';
                elsif event_kind = 'release' then
                    if transition.kind = 'release' then
                        return '{"status":"already_released_shadow","mode":"shadow","earned":false}';
                    end if;
                    -- A changed review needs the separately approved reconciliation before release.
                    if (last_event(subject, purpose, array['prepare','adjust'])).command->>'decision_id' is distinct from decision.id
                       or (transition.kind = 'hold' and clearance.position <= transition.position) then
                        return blocked;
                    end if;
                    result := 'released_shadow';
                else
                    deltas := item->'allocation_deltas';
                    if jsonb_typeof(deltas) is distinct from 'object' or deltas = '{}'::jsonb
                       or jsonb_typeof(item->'amount_delta') is distinct from 'number'
                       or (item->>'amount_delta' ~ '^-?[0-9]{1,16}$') is not true
                       or scoped_id(item->>'adjustment_ref') is not true then
                        raise exception 'invalid accounting adjustment';
                    end if;
                    identity_key := 'adjustment:' || (item->>'adjustment_ref');
                    insert into identities values (purpose, identity_key, subject) on conflict do nothing;
                    if not found then
                        return '{"status":"adjustment_exists","mode":"shadow","earned":false}';
                    end if;
                    if (select not bool_and(scoped_id(key) and jsonb_typeof(value) = 'number'
                          and value::text ~ '^-?[0-9]{1,16}$') from jsonb_each(deltas)) then
                        raise exception 'invalid adjustment allocations';
                    end if;
                    if (select sum(value::text::numeric) from jsonb_each(deltas)) <> (item->>'amount_delta')::numeric then
                        raise exception 'nonconserving adjustment';
                    end if;
                    current_shares := coalesce(
                        (last_event(subject, purpose, array['adjust'])).command->'target_allocations',
                        (select command->'allocations' from events where id = pool.id)
                    );
                    if exists (
                        select from jsonb_each(deltas) d
                        where (not (current_shares ? d.key) and not (decision.command->'allocations' ? d.key))
                           or coalesce((current_shares->>d.key)::numeric,0) + d.value::text::numeric < 0
                    ) then
                        raise exception 'unsupported or negative adjustment allocation';
                    end if;
                    select jsonb_object_agg(shares.beneficiary, shares.quantity), sum(shares.quantity)
                    into projected_shares, projected_amount
                    from (
                        select key as beneficiary,
                            coalesce(c.value::text::numeric,0) + coalesce(d.value::text::numeric,0) as quantity
                        from jsonb_each(current_shares) c full join jsonb_each(deltas) d using (key)
                    ) shares;
                    if projected_shares is distinct from item->'target_allocations'
                       or to_jsonb(projected_amount) is distinct from item->'target_amount'
                       or to_jsonb(projected_amount) is distinct from decision.command->'amount'
                       or (select jsonb_object_agg(key, value) from jsonb_each(projected_shares) where value <> '0'::jsonb)
                           is distinct from decision.command->'allocations' then
                        raise exception 'adjustment result differs from the authorized target';
                    end if;
                    result := 'adjusted_shadow';
                end if;
            end if;
        end if;
    end if;

    acknowledgment := jsonb_build_object('event_id', event_id, 'status', result, 'mode', 'shadow', 'earned', false);
    insert into events (id, work_id, basis, kind, command, acknowledgment)
    values (event_id, subject, purpose, event_kind, item, acknowledgment) returning position into event_position;
    if event_kind = 'prepare' then
        insert into pools values (subject, purpose, event_id, amount);
        insert into entitlements
        select subject, purpose, key, value::text::bigint from jsonb_each(shares);
    elsif event_kind = 'adjust' then
        insert into entitlements
        select subject, purpose, key, 0 from jsonb_each(deltas)
        on conflict do nothing;
    end if;
    if event_kind in ('prepare','hold','release','adjust') then
        insert into outbox (id, position, work_id, basis) values (event_id, event_position, subject, purpose);
    end if;
    return acknowledgment;
end;
$$;

create function contribution_points_v1.shadow_work(p_work text, p_basis text)
returns jsonb language sql stable set search_path = pg_catalog, contribution_points_v1 as $$
    with scoped_page as (
        select position, command, acknowledgment from events
        where work_id = p_work and basis = p_basis and shadow_enabled() order by position limit 51
    ), numbered as (
        select *, row_number() over (order by position) as n from scoped_page
    )
    select jsonb_build_object('mode','shadow','earned',false,'has_more',count(*) > 50,'events',coalesce(
        jsonb_agg(jsonb_build_object('item', command, 'acknowledgment', acknowledgment) order by position)
            filter (where n <= 50), '[]'::jsonb
    )) from numbered;
$$;

create function contribution_points_v1.shadow_context(
    p_work text, p_basis text, p_delivery text, p_refs jsonb, p_adjustments boolean
)
returns jsonb language plpgsql stable set search_path = pg_catalog, contribution_points_v1 as $$
begin
    if not shadow_enabled() then return '{"mode":"shadow","earned":false,"events":[]}'; end if;
    if scoped_id(p_work) is not true or scoped_id(p_basis) is not true
       or scoped_id(p_delivery) is not true or jsonb_typeof(p_refs) is distinct from 'array' then
        raise exception 'invalid contribution context';
    end if;
    if jsonb_array_length(p_refs) > 4 or exists (
        select from jsonb_array_elements(p_refs) r where jsonb_typeof(r) <> 'string' or not scoped_id(r #>> '{}')
    ) then
        raise exception 'invalid contribution context references';
    end if;
    return (
        with requested as (
            select jsonb_array_elements_text(p_refs) as id
            union select p_delivery
            union (select id from events where work_id = p_work and basis = p_basis and kind = 'capture'
                   order by position desc limit 1)
            union (select id from events where p_adjustments and work_id = p_work and basis = p_basis and kind = 'adjust'
                   order by position desc limit 1)
        )
        select jsonb_build_object('mode','shadow','earned',false,'events', coalesce(
            jsonb_agg(jsonb_build_object('item', e.command, 'acknowledgment', e.acknowledgment) order by e.position), '[]'::jsonb
        )) from requested r join events e using (id) where e.work_id = p_work and e.basis = p_basis
    );
end;
$$;

create function contribution_points_v1.shadow_contributor(p_beneficiary text)
returns jsonb language sql stable set search_path = pg_catalog, contribution_points_v1 as $$
    select jsonb_build_object('mode','shadow','earned',false,'records', coalesce(jsonb_agg(
        jsonb_build_object('work_id', t.work_id, 'basis', t.basis, 'pool_id', p.id,
            'original_hypothetical_amount', t.original_amount,
            'hypothetical_amount', coalesce(
                ((last_event(t.work_id,t.basis,array['adjust'])).command->'target_allocations'->>t.beneficiary)::bigint,
                t.original_amount
            ),
            'status', (last_event(t.work_id, t.basis, array['prepare','hold','release'])).acknowledgment->>'status')
        order by t.work_id collate "C", t.basis collate "C"
    ), '[]'::jsonb))
    from (select * from entitlements where beneficiary = p_beneficiary and shadow_enabled()
          order by work_id, basis limit 50) t join pools p using (work_id, basis);
$$;

create function contribution_points_v1.shadow_history(
    p_work text, p_basis text, p_after bigint, p_limit integer, p_through bigint default null
)
returns jsonb language plpgsql stable set search_path = pg_catalog, contribution_points_v1 as $$
begin
    if not shadow_enabled() then return '{"status":"disabled","mode":"shadow","earned":false}'; end if;
    if scoped_id(p_work) is not true or scoped_id(p_basis) is not true
       or p_after is null or p_after < 0 or p_limit is null or p_limit not between 1 and 100 then
        raise exception 'invalid history scope, cursor or limit';
    end if;
    if p_through is null then
        select coalesce((select position from events where work_id = p_work and basis = p_basis
                         order by position desc limit 1), 0) into p_through;
    end if;
    if p_after > p_through or exists (
        select from unnest(array[p_after,p_through]) as c(cursor)
        where c.cursor <> 0 and not exists (
            select from events e where e.work_id = p_work and e.basis = p_basis and e.position = c.cursor
        )
    ) then
        raise exception 'history cursor is outside the scoped journal';
    end if;
    return (
        with candidates as (
            select position, command, acknowledgment from events
            where work_id = p_work and basis = p_basis and position > p_after and position <= p_through
            order by position limit p_limit + 1
        ), numbered as (
            select *, row_number() over (order by position) as n, lag(position, 1, p_after) over (order by position) as previous
            from candidates
        )
        select jsonb_build_object('mode','shadow','earned',false, 'through',p_through::text,
            'next_after', coalesce(max(position) filter (where n <= p_limit), p_after)::text,
            'has_more', count(*) > p_limit,
            'events', coalesce(jsonb_agg(jsonb_build_object(
                'position', position::text, 'previous_position', previous::text, 'item', command, 'acknowledgment', acknowledgment
            ) order by position) filter (where n <= p_limit), '[]'::jsonb))
        from numbered
    );
end;
$$;

create function contribution_points_v1.shadow_summary(p_work text, p_basis text)
returns jsonb language sql stable set search_path = pg_catalog, contribution_points_v1 as $$
    select jsonb_build_object('mode','shadow','earned',false,'events', coalesce(
        jsonb_agg(jsonb_build_object('item', e.command, 'acknowledgment', e.acknowledgment) order by e.position), '[]'::jsonb
    ))
    from unnest(array['capture','alias','adoption','decision','clearance','authorization','prepare','hold','release','adjust']) as k(kind)
    cross join lateral (
        select position, command, acknowledgment from events
        where work_id = p_work and basis = p_basis and kind = k.kind
        order by position desc limit 1
    ) e where shadow_enabled();
$$;

create function contribution_points_v1.shadow_replay_checkpoint(p_stream text, p_work text, p_basis text)
returns jsonb language sql stable set search_path = pg_catalog, contribution_points_v1 as $$
    select jsonb_build_object('mode','shadow','earned',false,'source_position', coalesce((
        select r.source_position from replay_checkpoints r
        where r.stream = p_stream and r.work_id = p_work and r.basis = p_basis and shadow_enabled()
    ), 0)::text);
$$;

create function contribution_points_v1.replay_shadow(
    p_stream text, p_source_position bigint, p_previous_position bigint, p_item jsonb, p_expected_ack jsonb
)
returns jsonb language plpgsql set search_path = pg_catalog, contribution_points_v1 as $$
declare
    subject text := p_item->>'work_id';
    purpose text := p_item->>'basis';
    input_event text := p_item->>'id';
    checkpoint bigint;
    prior replay_receipts;
    local_event events;
    ack jsonb;
begin
    if not shadow_enabled() then return '{"status":"disabled","mode":"shadow","earned":false}'; end if;
    if scoped_id(p_stream) is not true or scoped_id(subject) is not true or scoped_id(purpose) is not true
       or scoped_id(input_event) is not true or jsonb_typeof(p_expected_ack) is distinct from 'object'
       or p_expected_ack->>'event_id' is distinct from input_event
       or p_expected_ack->>'mode' is distinct from 'shadow' or p_expected_ack->'earned' is distinct from 'false'::jsonb
       or p_previous_position is null or p_previous_position < 0 or p_source_position is null
       or p_source_position <= p_previous_position then
        raise exception 'invalid replay envelope';
    end if;

    perform pg_advisory_xact_lock(270294, hashtext(p_stream || chr(31) || subject || chr(31) || purpose));
    select * into prior from replay_receipts
    where stream = p_stream and work_id = subject and basis = purpose and source_position = p_source_position;
    if found then
        select * into local_event from events where id = prior.event_id;
        if prior.previous_position <> p_previous_position or local_event.command::text <> p_item::text
           or local_event.acknowledgment <> p_expected_ack then
            return '{"status":"replay_conflict","mode":"shadow","earned":false}';
        end if;
        ack := local_event.acknowledgment;
    else
        select coalesce((select source_position from replay_checkpoints
                         where stream = p_stream and work_id = subject and basis = purpose), 0) into checkpoint;
        if checkpoint <> p_previous_position then
            return jsonb_build_object('status','replay_gap','mode','shadow','earned',false,'source_position',checkpoint::text);
        end if;
        perform pg_advisory_xact_lock(270291, hashtext(input_event));
        if not capability_enabled(event_capability(p_item->>'kind')) then
            return '{"status":"disabled","mode":"shadow","earned":false}';
        end if;
        ack := apply_shadow(p_item);
        if ack is distinct from p_expected_ack then raise exception 'replay acknowledgment mismatch'; end if;
        insert into replay_receipts values (p_stream, subject, purpose, p_source_position, p_previous_position, input_event);
        insert into replay_checkpoints values (p_stream, subject, purpose, p_source_position)
        on conflict (stream, work_id, basis) do update set source_position = excluded.source_position;
    end if;
    return jsonb_build_object('status','replayed','mode','shadow','earned',false,
                              'source_position',p_source_position::text,'acknowledgment',ack);
end;
$$;

create function contribution_points_v1.project_shadow(p_batch_id text, p_limit integer)
returns jsonb language plpgsql set search_path = pg_catalog, contribution_points_v1 as $$
declare
    prior projection_batches;
    item record;
    applied text[] := array[]::text[];
    high_position bigint := 0;
    checkpoint projection_checkpoint;
    ack jsonb;
begin
    if not shadow_enabled() then return '{"status":"disabled","mode":"shadow","earned":false}'; end if;
    if scoped_id(p_batch_id) is not true or p_limit is null or p_limit not between 1 and 64 then
        raise exception 'invalid projector batch or limit';
    end if;
    perform pg_advisory_xact_lock(270293, 0);
    select * into prior from projection_batches where id = p_batch_id;
    if found then
        if prior.batch_limit <> p_limit then return '{"status":"batch_conflict","mode":"shadow","earned":false}'; end if;
        return prior.acknowledgment;
    end if;
    if not capability_enabled('projection') then return '{"status":"disabled","mode":"shadow","earned":false}'; end if;

    -- Pending membership, not a global maximum, decides eligibility after a late commit.
    for item in
        select o.id, o.work_id, o.basis, o.position, e.kind, e.command, e.acknowledgment
        from outbox o join events e using (id)
        where o.projected_at is null order by o.position limit p_limit
    loop
        if item.kind = 'prepare' then
            insert into projected_pools values (item.work_id, item.basis, item.id, 'prepared_shadow');
            insert into projected_entitlements
            select item.work_id, item.basis, key, value::text::bigint, value::text::bigint
            from jsonb_each(item.command->'allocations');
        else
            if not exists (select from projected_pools p where p.work_id = item.work_id and p.basis = item.basis
                           and p.pool_id = item.command->>'pool_id') then
                raise exception 'projector has no matching predecessor pool';
            end if;
            if item.kind = 'adjust' then
                insert into projected_entitlements
                select item.work_id, item.basis, key, 0, value::text::bigint
                from jsonb_each(item.command->'target_allocations')
                on conflict (work_id,basis,beneficiary) do update set amount = excluded.amount;
            else
                update projected_pools set status = item.acknowledgment->>'status'
                where work_id = item.work_id and basis = item.basis;
            end if;
        end if;
        insert into projection_receipts values (item.id, p_batch_id);
        update outbox set projected_at = clock_timestamp() where id = item.id;
        applied := array_append(applied, item.id);
        high_position := item.position;
    end loop;

    update projection_checkpoint set processed_count = processed_count + cardinality(applied),
        last_position = greatest(last_position, high_position) returning * into checkpoint;
    ack := jsonb_build_object('status','projected','mode','shadow','earned',false,'batch_id',p_batch_id,
        'event_ids', to_jsonb(applied), 'processed', cardinality(applied),
        'checkpoint_count',checkpoint.processed_count::text, 'last_position',checkpoint.last_position::text);
    insert into projection_batches values (p_batch_id, p_limit, ack);
    return ack;
end;
$$;

create function contribution_points_v1.shadow_projected_contributor(
    p_beneficiary text, p_after_work text default null, p_after_basis text default null, p_limit integer default 50
)
returns jsonb language plpgsql stable set search_path = pg_catalog, contribution_points_v1 as $$
begin
    if not shadow_enabled() then return '{"status":"disabled","mode":"shadow","earned":false,"records":[]}'; end if;
    if scoped_id(p_beneficiary) is not true or p_limit is null or p_limit not between 1 and 100
       or ((p_after_work is null) <> (p_after_basis is null))
       or (p_after_work is not null and (not scoped_id(p_after_work) or not scoped_id(p_after_basis))) then
        raise exception 'invalid contributor projection scope, cursor or limit';
    end if;
    return (
        with candidates as (
            select t.work_id,t.basis,p.pool_id,t.original_amount,t.amount,p.status
            from projected_entitlements t join projected_pools p using (work_id,basis)
            where t.beneficiary = p_beneficiary and (p_after_work is null or
                  (t.work_id collate "C",t.basis collate "C") > (p_after_work collate "C",p_after_basis collate "C"))
            order by t.work_id collate "C",t.basis collate "C" limit p_limit+1
        ), numbered as (
            select *, row_number() over (order by work_id collate "C", basis collate "C") as n from candidates
        )
        select jsonb_build_object('mode','shadow','earned',false,
            'projection_paused',(select paused from controls where capability = 'projection'),
            'has_more', count(*) > p_limit,
            'next_after_work', max(work_id) filter (where n = p_limit),
            'next_after_basis', max(basis) filter (where n = p_limit),
            'records', coalesce(jsonb_agg(jsonb_build_object('work_id',work_id,'basis',basis,
                'pool_id',pool_id,'original_hypothetical_amount',original_amount,'hypothetical_amount',amount,'status',status)
                order by n) filter (where n <= p_limit), '[]'::jsonb))
        from numbered
    );
end;
$$;

-- Explicit offline scoped audit. Re-derive amounts from immutable original allocations and all that work's deltas.
-- Run with an operator statement timeout; ordinary projections and hot-path requests do not call it.
create function contribution_points_v1.shadow_reconcile(p_work text, p_basis text)
returns jsonb language plpgsql stable set search_path = pg_catalog, contribution_points_v1 as $$
begin
    if not shadow_enabled() then return '{"status":"disabled","mode":"shadow","earned":false}'; end if;
    if scoped_id(p_work) is not true or scoped_id(p_basis) is not true then raise exception 'invalid reconciliation scope'; end if;
    return (
        with movements as (
            select d.key as beneficiary, sum(d.value::text::numeric) as delta
            from events e cross join lateral jsonb_each(e.command->'allocation_deltas') d
            where e.work_id = p_work and e.basis = p_basis and e.kind = 'adjust' group by d.key
        ), expected as (
            select e.beneficiary,e.original_amount,e.original_amount + coalesce(m.delta,0) as amount
            from entitlements e left join movements m using (beneficiary)
            where e.work_id = p_work and e.basis = p_basis
        ), actual as (
            select beneficiary, original_amount, amount from projected_entitlements where work_id = p_work and basis = p_basis
        ), comparison as (
            select count(*) as differences from expected e full join actual a using (beneficiary)
            where (e.beneficiary,e.original_amount,e.amount) is distinct from (a.beneficiary,a.original_amount,a.amount)
        ), scope as (
            select (select id from pools where work_id = p_work and basis = p_basis) as expected_pool,
                (select pool_id from projected_pools where work_id = p_work and basis = p_basis) as projected_pool,
                (last_event(p_work,p_basis,array['prepare','hold','release'])).acknowledgment->>'status' as expected_status,
                (select status from projected_pools where work_id = p_work and basis = p_basis) as projected_status,
                exists (select from outbox where work_id = p_work and basis = p_basis and projected_at is null) as pending
        )
        select jsonb_build_object('mode','shadow','earned',false,'status',
            case when scope.pending then 'pending_projection'
                 when (expected_pool,expected_status) is distinct from (projected_pool,projected_status) or differences <> 0 then 'mismatch'
                 when expected_pool is null then 'no_pool' else 'reconciled' end,
            'entitlement_differences',differences,'expected_status',expected_status,'projected_status',projected_status)
        from comparison cross join scope
    );
end;
$$;

create function contribution_points_v1.shadow_monitor(p_work text, p_basis text)
returns jsonb language plpgsql stable set search_path = pg_catalog, contribution_points_v1 as $$
declare
    capture events;
    decision events;
    clearance events;
    permit events;
    pending outbox;
    dependencies jsonb;
    dependency_evidence jsonb;
    contributors jsonb;
    missing_dependencies integer;
    unallocated_contributors integer;
begin
    if not shadow_enabled() then return '{"status":"disabled","mode":"shadow","earned":false}'; end if;
    if scoped_id(p_work) is not true or scoped_id(p_basis) is not true then raise exception 'invalid monitor scope'; end if;
    capture := last_event(p_work,p_basis,array['capture']);
    decision := last_event(p_work,p_basis,array['decision']);
    clearance := last_event(p_work,p_basis,array['clearance']);
    permit := last_event(p_work,p_basis,array['authorization']);
    dependencies := capture.command#>'{signed_packet,payload,dependencies}';
    dependency_evidence := capture.command#>'{signed_packet,payload,dependency_evidence}';
    contributors := capture.command#>'{dossier,contributor_ids}';
    if jsonb_typeof(dependencies) = 'array' then
        select count(*) into missing_dependencies from (
            select key from jsonb_array_elements_text(dependencies) as d(key) limit 64
        ) declared where not (coalesce(dependency_evidence, '{}'::jsonb) ? declared.key);
    end if;
    if jsonb_typeof(contributors) = 'array' then
        select count(*) into unallocated_contributors from (
            select key from jsonb_array_elements_text(contributors) as d(key) limit 64
        ) declared where not (coalesce(case when decision.command->>'capture_id' = capture.id
                                         then decision.command->'allocations' end, '{}'::jsonb) ? declared.key);
    end if;
    select * into pending from outbox where work_id = p_work and basis = p_basis and projected_at is null
    order by position limit 1;
    return jsonb_build_object('mode','shadow','earned',false,'status',
        case when capture.id is null then 'awaiting_capture'
             when capture.command#>>'{signed_packet,payload,verification}' = 'awaiting_verification' then 'awaiting_verification'
             when capture.command#>>'{signed_packet,payload,verification}' = 'contested' then 'verification_contested'
             when coalesce(missing_dependencies,0) > 0 then 'awaiting_dependencies'
             when (decision.id is null or decision.command->>'capture_id' is distinct from capture.id)
                  and contributors = '[]'::jsonb then 'awaiting_attribution'
             when decision.id is null or decision.command->>'capture_id' is distinct from capture.id then 'awaiting_recognition'
             when decision.acknowledgment->>'status' = 'decision_conflict' then 'disagreement'
             when decision.command->>'disposition' <> 'eligible' then decision.command->>'disposition'
             when clearance.command->>'decision_id' is distinct from decision.id
                  or clearance.command->'complete' is distinct from 'true'::jsonb
                  or clearance.command->>'overlap' <> 'clear' then 'awaiting_accounting_clearance'
             when permit.command->>'decision_id' is distinct from decision.id
                  or permit.command->'enabled' is distinct from 'true'::jsonb then 'awaiting_execution_authorization'
             else 'approved_shadow' end,
        'capture_id',capture.id,'decision_id',decision.id,'clearance_id',clearance.id,'authorization_id',permit.id,
        'unresolved_dependencies',missing_dependencies,'contributors_without_allocation',unallocated_contributors,
        'case_pending_projection', pending.id is not null,'oldest_pending_at',pending.recorded_at,
        'paused', (select jsonb_object_agg(capability,paused) from controls),
        'projection_checkpoint_count', (select processed_count::text from projection_checkpoint),
        'projection_last_position', (select last_position::text from projection_checkpoint));
end;
$$;

revoke all on all sequences in schema contribution_points_v1 from public;
revoke all on all tables in schema contribution_points_v1 from public;
revoke all on all functions in schema contribution_points_v1 from public;
commit;
