-- Disposable review only. Preserve the frozen 029–034 files.
begin;
select lts_automated_points.require_shadow();

create or replace function lts_recognition_shadow_control.check_release() returns trigger
language plpgsql security definer set search_path = pg_catalog, lts_recognition_shadow_control as $$
begin
    perform lts_automated_points.require_shadow();
    if (select paused from scope where singleton for share) is distinct from false then
        raise exception 'recognition shadow scope is paused';
    end if;
    if exists (select from revoked_authorizations where authorization_id = new.authorization_id) then
        raise exception 'recognition shadow authorization was revoked';
    end if;
    -- An earlier check can expire while waiting on custody. Check after the lock.
    if not exists (select from lts_automated_points.authorizations
                   where id = new.authorization_id and expires_at > clock_timestamp()) then
        raise exception 'recognition shadow authorization expired before movement';
    end if;
    return new;
end $$;

commit;
