-- Disposable shadow qualification only. No legacy writer or production role is changed.
begin;
select lts_automated_points.require_shadow();

create role lts_recognition_shadow_custodian nologin;
create schema lts_recognition_shadow_control;
revoke all on schema lts_recognition_shadow_control from public;

create table lts_recognition_shadow_control.scope (
    singleton boolean primary key check (singleton),
    paused boolean not null
);
insert into lts_recognition_shadow_control.scope values (true, true);

create table lts_recognition_shadow_control.revoked_authorizations (
    authorization_id text primary key references lts_automated_points.authorizations(id),
    custody_evidence_digest text not null check (custody_evidence_digest ~ '^[0-9a-f]{64}$'),
    recorded_at timestamptz not null default clock_timestamp()
);

create function lts_recognition_shadow_control.set_paused(value boolean) returns void
language plpgsql security definer set search_path = pg_catalog, lts_recognition_shadow_control as $$
begin
    perform lts_automated_points.require_shadow();
    update scope set paused = value where singleton;
end $$;

create function lts_recognition_shadow_control.revoke_authorization(target text, evidence text) returns void
language plpgsql security definer set search_path = pg_catalog, lts_recognition_shadow_control as $$
declare
    result_digest text;
begin
    perform lts_automated_points.require_shadow();
    select valuation_digest into strict result_digest from lts_automated_points.authorizations where id = target;
    -- Same exact-result lock as 030 apply_shadow. A committed withdrawal wins over later application.
    perform pg_advisory_xact_lock(270304, hashtext(result_digest));
    insert into revoked_authorizations (authorization_id, custody_evidence_digest)
        values (target, evidence) on conflict (authorization_id) do nothing;
    if not exists (
        select from revoked_authorizations where authorization_id = target and custody_evidence_digest = evidence
    ) then
        raise exception 'revocation already bound to different evidence';
    end if;
end $$;

create function lts_recognition_shadow_control.check_release() returns trigger
language plpgsql security definer set search_path = pg_catalog, lts_recognition_shadow_control as $$
begin
    perform lts_automated_points.require_shadow();
    if (select paused from scope where singleton for share) is distinct from false then
        raise exception 'recognition shadow scope is paused';
    end if;
    if exists (select from revoked_authorizations where authorization_id = new.authorization_id) then
        raise exception 'recognition shadow authorization was revoked';
    end if;
    return new;
end $$;

create trigger recognition_shadow_commit_controls before insert on lts_automated_points.movements
    for each row execute function lts_recognition_shadow_control.check_release();

revoke all on all functions in schema lts_recognition_shadow_control from public;
grant usage on schema lts_recognition_shadow_control to lts_recognition_shadow_custodian;
grant execute on function lts_recognition_shadow_control.set_paused(boolean),
    lts_recognition_shadow_control.revoke_authorization(text, text) to lts_recognition_shadow_custodian;
commit;
