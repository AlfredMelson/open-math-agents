-- Private strict mathematical awards reuse the journal, authorizations and outbox.
begin;
select lts_automated_points.require_shadow();

alter table lts_automated_points.policies drop constraint policies_rule_id_check;
alter table lts_automated_points.policies add check (rule_id in ('E02-matched-cpu-v1', 'mathematical-verified-units-v1'));

create table lts_automated_points.mathematical_policies (
    digest text primary key,
    contract_wire text not null,
    approval_digest text not null
);
create table lts_automated_points.mathematical_cuts (
    generation bigint generated always as identity primary key,
    digest text unique not null,
    source_cut_digest text not null
);
create table lts_automated_points.mathematical_cut_entries (
    cut_digest text not null references lts_automated_points.mathematical_cuts (digest),
    work_id text not null,
    decision_digest text not null,
    entry jsonb not null,
    primary key (cut_digest, decision_digest),
    unique (cut_digest, work_id)
);
create table lts_automated_points.mathematical_bindings (
    valuation_digest text not null references lts_automated_points.valuations (digest),
    accounting_digest text not null,
    accounting_issuer text not null,
    cut_digest text not null,
    decision_digest text not null,
    primary key (valuation_digest, accounting_digest),
    foreign key (cut_digest, decision_digest)
        references lts_automated_points.mathematical_cut_entries (cut_digest, decision_digest)
);

create function lts_automated_points.math_hash(wire text) returns text
language sql immutable strict as $$
    select encode(sha256(convert_to(wire, 'UTF8')), 'hex')
$$;

create function lts_automated_points.require_mathematical_custody() returns void
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
begin
    perform require_shadow();
    -- Follow the scope lock before the strict recovery/frontier lock.
    perform 1 from lts_recognition_shadow_control.scope where singleton for share;
    perform pg_advisory_xact_lock_shared(270311, 0);
    if exists (select from strict_restore where quarantine_epoch is not null) then
        raise exception 'mathematical custody is quarantined pending strict restore';
    end if;
end $$;

create function lts_automated_points.register_mathematical_policy(contract_wire text, approval_digest text) returns text
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    approved mathematical_policies;
    policy jsonb;
    policy_digest text;
begin
    perform require_mathematical_custody();
    if contract_wire is null or octet_length(contract_wire) > 8192
       or not lts_recognition_snapshot.is_digest(approval_digest) then
        raise exception 'invalid independently approved mathematical policy';
    end if;
    policy := contract_wire::jsonb;
    policy_digest := math_hash(contract_wire);
    if policy->>'schema' is distinct from 'lts.mathematical-valuation.v2'
       or coalesce(policy->>'revision' !~ '^[a-z0-9][a-z0-9.-]{0,100}$', true)
       or jsonb_typeof(policy->'rules') is distinct from 'array' then
        raise exception 'invalid mathematical policy wire';
    end if;
    insert into mathematical_policies values (policy_digest, contract_wire, approval_digest) on conflict do nothing;
    select * into strict approved from mathematical_policies where digest = policy_digest;
    if (approved.contract_wire, approved.approval_digest) is distinct from (contract_wire, approval_digest) then
        raise exception 'mathematical policy approval is immutable';
    end if;
    insert into policies
        select 'lts-mathematical-valuation', policy->>'revision', policy_digest, 'mathematical-verified-units-v1', band, minor
        from (values ('limited', 50), ('substantive', 300), ('material', 1000), ('major', 2000)) rates(band, minor)
        on conflict do nothing;
    return policy_digest;
end $$;

create function lts_automated_points.mathematical_band(decision jsonb, contract jsonb) returns jsonb
language plpgsql immutable set search_path = pg_catalog, lts_automated_points as $$
declare
    candidate jsonb;
    count_units integer;
    exceptional_from integer;
    exceptional_rate bigint;
    amount numeric;
    matched_band text;
begin
    select rule into strict candidate from jsonb_array_elements(contract->'rules') rule
        where rule->>'route' = decision->>'route';
    count_units := (decision->>'impactUnits')::integer;
    exceptional_from := (candidate->>'exceptionalFrom')::integer;
    if count_units >= exceptional_from then
        exceptional_rate := (candidate->>'exceptionalRateMinor')::bigint;
        if exceptional_rate is null or exceptional_rate <= 0 then
            raise exception 'mathematical exceptional calculation is outside the approved contract';
        end if;
        amount := 2000 + (count_units - exceptional_from + 1)::numeric * exceptional_rate;
        matched_band := 'exceptional';
    else
        select threshold->>'band' into strict matched_band from jsonb_array_elements(candidate->'thresholds') threshold
            where (threshold->>'minimum')::integer <= count_units
            order by (threshold->>'minimum')::integer desc limit 1;
        amount := case matched_band when 'limited' then 50 when 'substantive' then 300
                  when 'material' then 1000 when 'major' then 2000 end;
    end if;
    if amount is null or amount > 9007199254740991 then
        raise exception 'invalid mathematical band amount';
    end if;
    return jsonb_build_object('band', matched_band, 'amountMinor', amount);
end $$;

create function lts_automated_points.activate_mathematical_cut(wire text, expected_digest text) returns bigint
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    cut jsonb;
    item jsonb;
    decision jsonb;
    contract jsonb;
    latest mathematical_cuts;
    new_generation bigint;
begin
    -- Serialize activation with binding/writing and external checkpoint verification.
    perform 1 from lts_recognition_shadow_control.scope where singleton for share;
    perform pg_advisory_xact_lock(270311, 0);
    perform require_mathematical_custody();
    if wire is null or octet_length(wire) > 500000 or expected_digest is distinct from math_hash(wire) then
        raise exception 'mathematical cut bytes do not match the independently verified digest';
    end if;
    cut := wire::jsonb;
    if cut->>'schema' is distinct from 'lts.mathematical-accounting-cut.v1'
       or not lts_recognition_snapshot.is_digest(cut->>'sourceCutDigest')
       or jsonb_typeof(cut->'entries') is distinct from 'array'
       or (select count(*) from json_object_keys(wire::json)) <> 3 then
        raise exception 'invalid mathematical cut wire';
    end if;
    if jsonb_array_length(cut->'entries') not between 1 and 512 then
        raise exception 'invalid mathematical cut size';
    end if;
    select * into latest from mathematical_cuts order by generation desc limit 1;
    if latest.digest = expected_digest then return latest.generation; end if;
    if exists (select from mathematical_cuts where digest = expected_digest) then
        raise exception 'a retired mathematical cut cannot be reactivated';
    end if;
    insert into mathematical_cuts (digest, source_cut_digest) values (expected_digest, cut->>'sourceCutDigest')
        returning generation into new_generation;
    for item in select value from jsonb_array_elements(cut->'entries') loop
        if jsonb_typeof(item) is distinct from 'object' or jsonb_typeof(item->'decision') is distinct from 'string'
           or jsonb_typeof(item->'beneficiaries') is distinct from 'array'
           or not lts_recognition_snapshot.is_digest(item->>'identityDigest')
           or not lts_recognition_snapshot.is_digest(item->>'accountingScopeDigest')
           or (select count(*) from jsonb_object_keys(item)) <> 4 then
            raise exception 'invalid mathematical custody entry';
        end if;
        if jsonb_array_length(item->'beneficiaries') not between 1 and 50
           or exists (select from jsonb_array_elements_text(item->'beneficiaries') beneficiary
                where beneficiary !~ '^github:[1-9][0-9]{0,19}$'
                    or (length(beneficiary) = 27 and beneficiary collate "C" > 'github:18446744073709551615' collate "C"))
           or item->'beneficiaries' is distinct from (
                select jsonb_agg(beneficiary order by beneficiary collate "C")
                from (select distinct value beneficiary from jsonb_array_elements_text(item->'beneficiaries')) ids) then
            raise exception 'invalid mathematical beneficiary custody';
        end if;
        decision := (item->>'decision')::jsonb;
        if decision->>'schema' is distinct from 'lts.mathematical-valuation-decision.v1'
           or decision->>'purposeId' is distinct from 'mathematical:verified-impact'
           or coalesce(decision->>'targetId' !~ '^[A-Za-z0-9_][A-Za-z0-9_.:''-]{0,159}$', true)
           or exists (select from unnest(array['policyDigest','registryDigest','scopeDigest','comparisonDigest',
                                               'selectionDigest','scoreEvidenceDigest']) key
                       where not lts_recognition_snapshot.is_digest(decision->>key))
           or decision->>'workId' is distinct from 'mathematical:' ||
                 math_hash(format('["lts.mathematical-effect.v1","%s"]', decision->>'scopeDigest'))
           or coalesce(decision->>'ordinal' !~ '^[1-9][0-9]{0,15}$', true)
           or coalesce(decision->>'impactUnits' !~ '^([1-9]|[1-5][0-9]|6[0-4])$', true)
           or jsonb_typeof(decision->'ordinal') is distinct from 'number'
           or jsonb_typeof(decision->'impactUnits') is distinct from 'number'
           or (select count(*) from json_object_keys((item->>'decision')::json)) <> 14 then
            raise exception 'invalid exact mathematical decision';
        end if;
        select contract_wire::jsonb into strict contract from mathematical_policies
            where digest = decision->>'policyDigest';
        if contract->>'revision' is distinct from decision->>'policyRevision'
           or contract->>'domainDigest' is distinct from decision->>'registryDigest' then
            raise exception 'mathematical decision does not bind the exact approved policy';
        end if;
        perform mathematical_band(decision, contract);
        insert into mathematical_cut_entries values (expected_digest, decision->>'workId',
            math_hash(item->>'decision'), item);
    end loop;
    return new_generation;
end $$;

alter function lts_automated_points.record_valuation(text, text, text) rename to record_e02_valuation;
revoke all on function lts_automated_points.record_e02_valuation(text, text, text) from lts_automated_points_scorer;

create function lts_automated_points.record_valuation(
    payload_text text, claimed_digest text, previous_movement text default null
) returns jsonb
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    candidate_facts jsonb;
    covered mathematical_cut_entries;
    decision jsonb;
    policy jsonb;
    expected jsonb;
    amount bigint;
    beneficiary_count integer;
    recorded valuations;
begin
    perform require_shadow();
    if payload_text is null or octet_length(payload_text) > 65536
       or claimed_digest is distinct from math_hash(payload_text) then
        raise exception 'valuation bytes do not match the claimed digest';
    end if;
    candidate_facts := payload_text::jsonb;
    if candidate_facts->>'purposeId' is distinct from 'mathematical:verified-impact' then
        return record_e02_valuation(payload_text, claimed_digest, previous_movement);
    end if;

    -- The writer also takes this pair lock before final custody checks. Use
    -- the same order so registration cannot invert it against recovery.
    perform pg_advisory_xact_lock(270292, hashtext((candidate_facts->>'workId') || chr(31) || (candidate_facts->>'purposeId')));
    perform require_mathematical_custody();
    select * into strict covered from mathematical_cut_entries e
        where e.cut_digest = (select digest from mathematical_cuts order by generation desc limit 1)
          and e.work_id = candidate_facts->>'workId';
    decision := (covered.entry->>'decision')::jsonb;
    select contract_wire::jsonb into strict policy from mathematical_policies where digest = decision->>'policyDigest';
    expected := mathematical_band(decision, policy);
    amount := (expected->>'amountMinor')::bigint;
    beneficiary_count := jsonb_array_length(covered.entry->'beneficiaries');
    if amount < beneficiary_count then raise exception 'mathematical allocations must all be positive'; end if;
    expected := expected || jsonb_build_object('policyId', 'lts-mathematical-valuation',
        'policyRevision', decision->>'policyRevision', 'policyDigest', decision->>'policyDigest',
        'evidenceDigest', math_hash(format('["%s","%s"]', covered.decision_digest, covered.entry->>'identityDigest')),
        'ruleId', 'mathematical-verified-units-v1', 'workId', covered.work_id,
        'purposeId', 'mathematical:verified-impact', 'allocations', (
            select jsonb_agg(jsonb_build_object('beneficiaryId', beneficiary,
                'entitlementId', math_hash(format('["%s","mathematical:verified-impact","%s"]', covered.work_id, beneficiary)),
                'minor', amount / beneficiary_count + case when position <= amount % beneficiary_count then 1 else 0 end)
                order by position)
            from jsonb_array_elements_text(covered.entry->'beneficiaries') with ordinality ids(beneficiary, position)));
    if candidate_facts is distinct from expected or (select count(*) from json_object_keys(payload_text::json)) <> 10
       or exists (select from json_array_elements(payload_text::json->'allocations') share
            where (select count(*) from json_object_keys(share)) <> 3) then
        raise exception 'mathematical award differs from the verified decision, amount or allocations';
    end if;

    select * into recorded from valuations where digest = claimed_digest;
    if found then
        if (recorded.payload, recorded.previous_movement_digest) is distinct from (payload_text, previous_movement) then
            raise exception 'mathematical valuation replay has different immutable inputs';
        end if;
        return jsonb_build_object('status', 'exact_replay', 'valuationDigest', claimed_digest, 'earned', false);
    end if;
    if previous_movement is not null and not exists (
        select from movements m join valuations v on v.digest = m.valuation_digest
        where m.digest = previous_movement and (m.work_id,m.purpose_id) = (covered.work_id,'mathematical:verified-impact')
          and v.facts->>'policyDigest' = decision->>'policyDigest'
          and v.facts->>'evidenceDigest' is distinct from candidate_facts->>'evidenceDigest'
    ) then
        raise exception 'mathematical correction requires new evidence and the original policy and exact predecessor';
    end if;
    insert into valuations values (claimed_digest, payload_text, covered.work_id, 'mathematical:verified-impact', candidate_facts, previous_movement);
    return jsonb_build_object('status', 'valuation_recorded', 'valuationDigest', claimed_digest, 'earned', false);
end $$;

create function lts_automated_points.bind_mathematical_effect(
    result_digest text, decision_digest text, accounting_digest text, accounting_issuer text, cut_digest text
) returns jsonb
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    covered mathematical_cut_entries;
    valuation valuations;
    bound mathematical_bindings;
    expected text;
begin
    perform pg_advisory_xact_lock(270304, hashtext(result_digest));
    perform require_mathematical_custody();
    if cut_digest is distinct from (select digest from mathematical_cuts order by generation desc limit 1)
       or valid_id(accounting_issuer) is not true then
        raise exception 'mathematical binding requires the active cut and accounting issuer';
    end if;
    select * into strict covered from mathematical_cut_entries e
        where (e.cut_digest, e.decision_digest) = (bind_mathematical_effect.cut_digest, bind_mathematical_effect.decision_digest);
    select * into strict valuation from valuations v where v.digest = result_digest;
    if (valuation.work_id, valuation.purpose_id, valuation.facts->>'policyDigest', valuation.facts->>'evidenceDigest')
       is distinct from (covered.work_id, 'mathematical:verified-impact',
            (covered.entry->>'decision')::jsonb->>'policyDigest',
            math_hash(format('["%s","%s"]', covered.decision_digest, covered.entry->>'identityDigest'))) then
        raise exception 'mathematical valuation does not bind the exact custody entry';
    end if;
    expected := math_hash(format(
        '["lts.automated-fact.v1","%s","accounting",{"disposition":"clear","evidenceDigest":"%s","policyDigest":"%s","purposeId":"mathematical:verified-impact","resultDigest":"%s","scopeDigest":"%s","workId":"%s"}]',
        accounting_issuer, valuation.facts->>'evidenceDigest', valuation.facts->>'policyDigest', result_digest,
        covered.entry->>'accountingScopeDigest', covered.work_id));
    if expected is distinct from accounting_digest then
        raise exception 'mathematical accounting digest does not bind the exact effect, result and scope';
    end if;
    insert into mathematical_bindings values (result_digest, accounting_digest, accounting_issuer, cut_digest, decision_digest)
        on conflict do nothing;
    if found then return '{"status":"mathematical_binding_recorded","earned":false}'; end if;
    select * into strict bound from mathematical_bindings b
       where (b.valuation_digest,b.accounting_digest) = (result_digest,bind_mathematical_effect.accounting_digest);
    if (bound.cut_digest,bound.decision_digest,bound.accounting_issuer) is distinct from (cut_digest,decision_digest,accounting_issuer) then
        raise exception 'mathematical binding has different immutable inputs';
    end if;
    return '{"status":"exact_replay","earned":false}';
end $$;

alter function lts_automated_points.require_semantic_binding(text, text) rename to require_e02_binding;

create function lts_automated_points.require_semantic_binding(result_digest text, accounting_fact text) returns void
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
begin
    if not exists (select from valuations where digest = result_digest and purpose_id = 'mathematical:verified-impact') then
        perform require_e02_binding(result_digest, accounting_fact);
        return;
    end if;
    perform require_mathematical_custody();
    if not exists (select from mathematical_bindings b where (b.valuation_digest,b.accounting_digest) = (result_digest,accounting_fact)
        and b.cut_digest = (select digest from mathematical_cuts order by generation desc limit 1)) then
        raise exception 'exact mathematical binding for the active cut is required';
    end if;
end $$;

-- Existing authorization trigger invokes the effective binding dispatcher.
-- For movements the mathematical branch keeps 035's pause/expiry checks
-- and 037's canonical work and purpose lock, without an E02 artifact edge.
drop trigger zz_recognition_semantic_movement on lts_automated_points.movements;
create trigger zz_recognition_semantic_movement before insert on lts_automated_points.movements
    for each row when (new.purpose_id <> 'mathematical:verified-impact')
    execute function lts_automated_points.check_semantic_movement();

create function lts_automated_points.check_mathematical_movement() returns trigger
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare permit authorizations;
begin
    select * into strict permit from authorizations where id = new.authorization_id;
    perform require_semantic_binding(new.valuation_digest, permit.evidence_digest);
    if permit.expires_at <= clock_timestamp() then raise exception 'mathematical authorization expired before movement'; end if;
    return new;
end $$;
create trigger zz_recognition_mathematical_movement before insert on lts_automated_points.movements
    for each row when (new.purpose_id = 'mathematical:verified-impact')
    execute function lts_automated_points.check_mathematical_movement();

alter function lts_recognition_delta.reconciliation_source(bigint) rename to reconciliation_source_e02_wire;
revoke execute on function lts_recognition_delta.reconciliation_source_e02_wire(bigint) from lts_recognition_snapshot_reconciler;
create function lts_recognition_delta.reconciliation_source(target bigint)
returns setof jsonb language sql stable security definer set search_path = pg_catalog, lts_recognition_delta as $$
    select case when row->>'purpose_id' = 'mathematical:verified-impact' then
        row || jsonb_build_object('mathematical', e.entry || jsonb_build_object(
            'accountingIssuer', b.accounting_issuer, 'decisionDigest', b.decision_digest,
            'approvalDigest', policy.approval_digest))
        else row end
    from reconciliation_source_e02_wire(target) row
    left join lts_automated_points.mathematical_bindings b
        on (b.valuation_digest,b.accounting_digest) = (row->>'valuation_digest',row->'authorization'->>'evidence_digest')
    left join lts_automated_points.mathematical_cut_entries e
        on (e.cut_digest,e.decision_digest) = (b.cut_digest,b.decision_digest)
    left join lts_automated_points.mathematical_policies policy
        on policy.digest = (e.entry->>'decision')::jsonb->>'policyDigest'
    order by (row->>'sequence')::bigint
$$;

alter function lts_automated_points.strict_journal_digest() rename to strict_journal_digest_without_mathematics;
create function lts_automated_points.strict_journal_digest() returns jsonb
language plpgsql stable security definer set search_path = pg_catalog, lts_automated_points set timezone = 'UTC' as $$
declare
    status jsonb := strict_journal_digest_without_mathematics();
    source regclass;
    rows_found bigint;
    table_digest text;
    pin jsonb := '{}'::jsonb;
begin
    foreach source in array array['mathematical_policies','mathematical_cuts','mathematical_cut_entries','mathematical_bindings']::regclass[] loop
        execute format($query$
            select count(*), math_hash(coalesce(string_agg(h, '' order by h collate "C"), ''))
            from (select math_hash(to_jsonb(row_data)::text) h from %s row_data limit 4097) bounded
        $query$, source) into rows_found, table_digest;
        if rows_found > 4096 then raise exception 'strict restore exceeds the independently audited mathematical journal limit'; end if;
        if rows_found > 0 then pin := pin || jsonb_build_object(source::text, jsonb_build_array(rows_found, table_digest)); end if;
    end loop;
    if pin = '{}'::jsonb then return status; end if;
    return status || jsonb_build_object('journalDigest', math_hash((status->>'journalDigest') || ':' || pin::text));
end $$;

revoke all on function lts_automated_points.math_hash(text), lts_automated_points.require_mathematical_custody(),
    lts_automated_points.register_mathematical_policy(text,text), lts_automated_points.mathematical_band(jsonb,jsonb),
    lts_automated_points.activate_mathematical_cut(text,text), lts_automated_points.record_valuation(text,text,text),
    lts_automated_points.bind_mathematical_effect(text,text,text,text,text), lts_automated_points.require_semantic_binding(text,text),
    lts_automated_points.check_mathematical_movement(), lts_automated_points.strict_journal_digest(),
    lts_recognition_delta.reconciliation_source(bigint) from public;
grant execute on function lts_automated_points.record_valuation(text,text,text) to lts_automated_points_scorer;
grant execute on function lts_automated_points.register_mathematical_policy(text,text),
    lts_automated_points.activate_mathematical_cut(text,text) to lts_recognition_shadow_custodian;
grant execute on function lts_automated_points.bind_mathematical_effect(text,text,text,text,text) to lts_automated_points_semantic;
grant execute on function lts_recognition_delta.reconciliation_source(bigint) to lts_recognition_snapshot_reconciler;
commit;
