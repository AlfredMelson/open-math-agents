-- Add expansion rates to the existing publication-policy catalogue, not a new ledger.
-- 046 stays byte-for-byte unchanged. No production roles, writes or release.
begin;
select lts_automated_points.require_shadow();
alter table lts_automated_points.policies drop constraint policies_rule_id_check;
alter table lts_automated_points.policies add constraint policies_rule_id_check check (
    rule_id in ('E02-matched-cpu-v1','mathematical-verified-units-v1') or
    (rule_id ~ '^expansion-[a-f][0-9]{2}-v1$' and
     lts_automated_points.expansion_engine(upper(substring(rule_id from 11 for 3))) is not null));
create function lts_automated_points.register_expansion_publication_rates(policy_digest text) returns text
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare p expansion_policies; rule jsonb;
begin
    perform require_mathematical_custody();
    perform pg_advisory_xact_lock(270320,1);
    select * into strict p from expansion_policies where digest=policy_digest;
    for rule in select value from jsonb_array_elements(p.policy_wire::jsonb->'rules') loop
        perform expansion_assert(expansion_engine(rule->>'category') is not null,'unknown expansion publication route');
        insert into policies select 'lts-expansion-shadow',p.policy_wire::jsonb->>'revision',p.digest,
            'expansion-'||lower(rule->>'category')||'-v1',rates.band,rates.minor
            from (values ('limited',50),('substantive',300),('material',1000),('major',2000)) rates(band,minor)
            on conflict do nothing;
    end loop;
    return p.digest;
end $$;
revoke all on function lts_automated_points.register_expansion_publication_rates(text) from public;
grant execute on function lts_automated_points.register_expansion_publication_rates(text) to lts_recognition_shadow_custodian;
commit;
