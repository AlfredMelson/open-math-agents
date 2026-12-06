-- Mixed revisions are allowed only within a pinned policy set in the disposable strict projection.
begin;
select lts_automated_points.require_shadow();

create table lts_recognition_delta.publication_policy_sets (
    epoch bigint primary key references lts_recognition_delta.controls,
    scope_digest text not null,
    anchor_digest text not null,
    policy_digests text[] not null,
    digest text not null,
    custody_digest text not null
);
alter table lts_recognition_delta.cuts add column policy_set_digest text;

create function lts_recognition_delta.pin_publication_policies(expected_epoch bigint, expected_scope text,
    anchor text, sealed_digests text, evidence text)
returns text language plpgsql security definer set search_path = pg_catalog, lts_recognition_delta as $$
declare entries jsonb; approved text[]; sealed text; prior publication_policy_sets;
begin
    perform lts_automated_points.require_shadow();
    if expected_epoch is null or expected_epoch < 1 or not lts_recognition_snapshot.is_digest(expected_scope)
       or not lts_recognition_snapshot.is_digest(anchor) or not lts_recognition_snapshot.is_digest(evidence)
       or sealed_digests is null or octet_length(sealed_digests) > 1100 then
        raise exception 'invalid publication policy set authority';
    end if;
    entries := sealed_digests::jsonb;
    if jsonb_typeof(entries) is distinct from 'array' then raise exception 'expected sealed policy digest array'; end if;
    if jsonb_array_length(entries) not between 2 and 16 or exists (
        select from jsonb_array_elements(entries) item
        where jsonb_typeof(item) <> 'string' or not lts_recognition_snapshot.is_digest(item #>> '{}')
    ) then raise exception 'invalid publication policy digests'; end if;
    approved := array(select value from jsonb_array_elements_text(entries) order by value collate "C");
    if not anchor = any(approved) or exists (
        select from unnest(approved) supplied(digest)
        where not exists (select from lts_automated_points.policies registered where registered.digest = supplied.digest)
    ) or cardinality(approved) <> (select count(distinct value) from unnest(approved) value) then
        raise exception 'policy set must contain the anchor and unique registered sealed revisions';
    end if;
    perform 1 from pointer where singleton and epoch = expected_epoch and scope_digest = expected_scope for update;
    if not found then raise exception 'publication policy set requires the active epoch and scope'; end if;
    sealed := encode(sha256(convert_to('lts-publication-policy-set-v1' || chr(10) || anchor || chr(10) ||
                       array_to_string(approved, chr(10)), 'UTF8')), 'hex');
    select * into prior from publication_policy_sets where epoch = expected_epoch;
    if found then
        if (prior.scope_digest, prior.anchor_digest, prior.policy_digests, prior.custody_digest)
           is distinct from (expected_scope, anchor, approved, evidence) then
            raise exception 'publication policy set is immutable within an epoch';
        end if;
        return prior.digest;
    end if;
    if exists (select from cuts where epoch = expected_epoch) then
        raise exception 'publication policy set must be pinned before preparing any cut';
    end if;
    insert into publication_policy_sets values (expected_epoch, expected_scope, anchor, approved, sealed, evidence);
    return sealed;
end $$;

create or replace function lts_recognition_delta.prepare_cut(expected_epoch bigint, expected_scope text, expected_policy text)
returns jsonb language plpgsql security definer set search_path = pg_catalog, lts_recognition_delta as $$
declare reply jsonb; approved_digest text; allowed_policies text[];
begin
    perform lts_automated_points.require_shadow();
    if expected_epoch is null or expected_epoch < 1 or not lts_recognition_snapshot.is_digest(expected_scope)
       or not lts_recognition_snapshot.is_digest(expected_policy) then raise exception 'invalid cut binding'; end if;
    -- Serialize preparation with the one-time policy-set pin for this epoch.
    perform 1 from pointer where singleton and epoch = expected_epoch and scope_digest = expected_scope for share;
    if not found then return '{"status":"cut_incomplete_or_scope_changed","earned":false}'; end if;
    select digest, policy_digests into approved_digest, allowed_policies
    from publication_policy_sets where epoch = expected_epoch and scope_digest = expected_scope
        and anchor_digest = expected_policy;
    if not found then
        if exists (select from publication_policy_sets where epoch = expected_epoch) then
            return '{"status":"cut_incomplete_or_scope_changed","earned":false}';
        end if;
        allowed_policies := array[expected_policy];
    end if;
    with scope as materialized (
        select p.epoch, p.generation, coalesce(b.through_revision, 0) as base_revision,
            coalesce(b.member_count, 0) as base_count, b.member_digest as base_digest, pc.revision
        from pointer p
        left join cuts b on b.generation = p.generation
        cross join lts_recognition_projection.projection_checkpoint pc
        where p.singleton and pc.singleton and p.epoch = expected_epoch and p.scope_digest = expected_scope
          and (b.generation is null or (b.policy_digest = expected_policy
              and b.policy_set_digest is not distinct from approved_digest))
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
        select count(*) as count, coalesce(bool_and(coalesce(observed_policy = any(allowed_policies), false)), true) as matches,
            encode(sha256(convert_to(coalesce(string_agg(
                movement_sequence::text || ':' || movement_digest || chr(10), '' order by movement_sequence), ''), 'UTF8')), 'hex') as digest
        from selected
    ), cut as (
        insert into cuts(epoch, scope_digest, policy_digest, base_generation, base_revision, through_revision,
                         captured_at, new_count, member_count, delta_digest, member_digest, policy_set_digest)
        select b.epoch, expected_scope, expected_policy, b.generation, b.base_revision, b.revision, statement_timestamp(),
            m.count, b.base_count + m.count, m.digest,
            case when b.base_digest is null then m.digest
                 when m.count = 0 then b.base_digest
                 else encode(sha256(convert_to(b.base_digest || ':' || m.count::text || ':' || m.digest, 'UTF8')), 'hex')
            end, approved_digest
        from bounds b cross join manifest m
        where m.matches and b.revisions = b.revision - b.base_revision and m.count = b.expected
        returning *
    )
    select jsonb_build_object('status', 'prepared', 'earned', false, 'cut', to_jsonb(cut)) into reply from cut;
    return coalesce(reply, '{"status":"cut_incomplete_or_scope_changed","earned":false}'::jsonb);
end $$;

revoke all on function lts_recognition_delta.pin_publication_policies(bigint, text, text, text, text) from public;
grant execute on function lts_recognition_delta.pin_publication_policies(bigint, text, text, text, text)
    to lts_recognition_snapshot_custodian;
commit;
