-- Candidate only. Install AFTER the frozen 045 in a new private Unix-socket
-- shadow database. Existing journal, roles, postings, outbox and projection
-- are reused. No production migration or release authorization.
begin;
select lts_automated_points.require_shadow();

create table lts_automated_points.expansion_policies (
    digest text primary key, policy_wire text not null, registry_wire text not null,
    approval_digest text not null, approval jsonb not null
);
create table lts_automated_points.expansion_cuts (
    generation bigint generated always as identity primary key,
    digest text unique not null, input_wire text not null,
    coverage_digest text not null, coverage jsonb not null
);
create table lts_automated_points.expansion_state (
    singleton boolean primary key check (singleton),
    fenced boolean not null, active_cut text references lts_automated_points.expansion_cuts(digest)
);
insert into lts_automated_points.expansion_state values (true,false,null);
create table lts_automated_points.expansion_prior (
    work_id text primary key, achievement_digest text unique not null, prior jsonb not null
);
create table lts_automated_points.expansion_prior_units (
    unit_digest text primary key, work_id text not null references lts_automated_points.expansion_prior(work_id)
);
create table lts_automated_points.expansion_incumbent_bindings (
    source_kind text not null, source_id text not null, source_digest text not null,
    work_id text unique not null references lts_automated_points.expansion_prior(work_id),
    primary key(source_kind,source_id)
);
create table lts_automated_points.expansion_cut_entries (
    cut_digest text not null references lts_automated_points.expansion_cuts(digest),
    work_id text not null, achievement_digest text not null, valuation_digest text not null,
    accounting_digest text not null, previous_movement_digest text references lts_automated_points.movements(digest),
    entry jsonb not null,
    primary key(cut_digest,work_id), unique(cut_digest,achievement_digest), unique(cut_digest,valuation_digest)
);
create table lts_automated_points.expansion_cut_units (
    cut_digest text not null, unit_digest text not null, work_id text not null,
    primary key(cut_digest,unit_digest),
    foreign key(cut_digest,work_id) references lts_automated_points.expansion_cut_entries(cut_digest,work_id)
);
create table lts_automated_points.expansion_authorization_cuts (
    authorization_id text primary key references lts_automated_points.authorizations(id),
    cut_digest text not null, work_id text not null,
    foreign key(cut_digest,work_id) references lts_automated_points.expansion_cut_entries(cut_digest,work_id)
);
create table lts_automated_points.expansion_origins (
    work_id text primary key, achievement_digest text unique not null,
    movement_digest text unique not null references lts_automated_points.movements(digest) deferrable initially deferred
);
create table lts_automated_points.expansion_origin_units (
    unit_digest text primary key, work_id text not null references lts_automated_points.expansion_origins(work_id)
);

create function lts_automated_points.expansion_assert(ok boolean, why text) returns void
language plpgsql immutable as $$ begin if ok is distinct from true then raise exception '%', why; end if; end $$;

-- Match the existing JS expansion canonical JSON (integer-only, ASCII keys).
-- Inputs are bounded by the outer wire admission, not arbitrary SQL clients.
create function lts_automated_points.expansion_canonical(v jsonb, depth integer default 0) returns text
language plpgsql immutable strict set search_path = pg_catalog, lts_automated_points as $$
declare result text;
begin
    perform expansion_assert(depth <= 20, 'expansion wire depth');
    case jsonb_typeof(v)
    when 'object' then
        select '{' || coalesce(string_agg(to_jsonb(key)::text || ':' || expansion_canonical(value,depth+1), ',' order by key collate "C"),'') || '}'
        into result from jsonb_each(v);
    when 'array' then
        select '[' || coalesce(string_agg(expansion_canonical(value,depth+1), ',' order by ordinality),'') || ']'
        into result from jsonb_array_elements(v) with ordinality;
    when 'number' then
        perform expansion_assert(v::text ~ '^-?(0|[1-9][0-9]*)$' and abs(v::text::numeric) <= 9007199254740991, 'expansion nonexact integer');
        result := v::text;
    else result := v::text;
    end case;
    return result;
end $$;
create function lts_automated_points.expansion_hash(v jsonb) returns text
language sql immutable strict set search_path = pg_catalog, lts_automated_points as $$
    select math_hash(expansion_canonical(v))
$$;
create function lts_automated_points.expansion_fact_digest(v jsonb, kind text) returns text
language plpgsql immutable set search_path = pg_catalog, lts_automated_points as $$
begin
    perform expansion_assert(jsonb_typeof(v) = 'object' and v ?& array['issuer','kind','body','signature']
        and (select count(*) from jsonb_object_keys(v)) = 4 and v->>'kind'=kind
        and valid_id(v->>'issuer') and jsonb_typeof(v->'body')='object'
        and v->>'signature' ~ '^[A-Za-z0-9+/]{86}==$','invalid expansion signed receipt envelope');
    -- Signature verification and signer independence are performed by the
    -- existing external custody verifier. The SQL role pins those exact bytes.
    return expansion_hash(jsonb_build_array('lts.expansion.fact.v1',v->>'issuer',kind,v->'body'));
end $$;
create function lts_automated_points.expansion_digest(v text) returns boolean
language sql immutable as $$ select coalesce(v ~ '^[a-f0-9]{64}$',false) $$;
create function lts_automated_points.expansion_units(v jsonb, maximum integer default 64) returns boolean
language plpgsql immutable set search_path = pg_catalog, lts_automated_points as $$
begin
    if jsonb_typeof(v) is distinct from 'array' then return false; end if;
    return jsonb_array_length(v) <= maximum
        and not exists(select from jsonb_array_elements(v) a where jsonb_typeof(a)<>'string' or not expansion_digest(a #>> '{}'))
        and v = coalesce((select jsonb_agg(u order by u collate "C") from (select distinct value u from jsonb_array_elements_text(v)) q),'[]'::jsonb);
end $$;
create function lts_automated_points.expansion_int(v jsonb, low numeric, high numeric) returns numeric
language plpgsql immutable set search_path = pg_catalog, lts_automated_points as $$
begin
    perform expansion_assert(jsonb_typeof(v)='number' and v::text ~ '^-?(0|[1-9][0-9]*)$','invalid expansion integer');
    perform expansion_assert(v::text::numeric between low and high,'expansion integer out of range');
    return v::text::numeric;
end $$;

-- Explicit route allowlist. Existing seven frozen routes are never relabeled.
create function lts_automated_points.expansion_engine(category text) returns text
language sql immutable as $$
select case category
    when 'A07' then 'bound'
    when 'E01' then 'metric:normalized_chars:down'
    when 'E03' then 'metric:peak_memory_bytes:down'
    when 'E04' then 'metric:dependency_cost:down'
    when 'E05' then 'metric:failed_supported_runs:down'
    when 'F04' then 'metric:successful_tasks:up'
    when 'F07' then 'metric:operational_cost:down'
    when 'F09' then 'metric:successful_tasks:up'
    else case when category=any(array['A02','A05','A08','A09','A10','A11','B01','B02','B03','B04','B05','B06','B07',
        'C01','C03','C04','C05','C06','C08','D01','D02','D03','D04','D05','D06','D07','D08','D09','D10',
        'E06','F01','F02','F03','F05','F06','F08','F10']) then 'units' else null end
end $$;

-- Recalculate canonical scope, measurement/bound milestones, band, exact
-- equal shares and digest bindings, independently of the submitted plan.
create function lts_automated_points.expansion_expected(
    policy jsonb, registry jsonb, approval jsonb, cut jsonb, packet jsonb
) returns jsonb
language plpgsql immutable set search_path = pg_catalog, lts_automated_points as $$
declare
    p_digest text := expansion_hash(policy); r_digest text := expansion_hash(registry);
    ap_digest text := expansion_fact_digest(approval,'expansion-calibration');
    frontier jsonb := packet->'frontier'->'body'; outcome jsonb := packet->'outcome'->'body';
    comparison jsonb := packet->'comparison'->'body'; identity_body jsonb := packet->'identity'->'body';
    clock_body jsonb := packet->'clock'->'body'; accounting jsonb := packet->'accounting'->'body';
    f_digest text := expansion_fact_digest(packet->'frontier','expansion-frontier');
    o_digest text := expansion_fact_digest(packet->'outcome','expansion-outcome');
    x_digest text := expansion_fact_digest(packet->'comparison','expansion-comparison');
    clock_digest text := expansion_fact_digest(packet->'clock','expansion-clock');
    i_digest text := expansion_fact_digest(packet->'identity','expansion-identity');
    a_digest text := expansion_fact_digest(packet->'accounting','expansion-accounting');
    d jsonb; rule jsonb; category text; engine text; work text; achievement text;
    raw text; mapped jsonb; attained jsonb := '[]'::jsonb; units jsonb; derived jsonb := '[]'::jsonb;
    n integer; measure jsonb; m jsonb; pair jsonb; guard jsonb; sample jsonb; milestone jsonb;
    index_i integer; index_j integer; seen_runs text[]; candidate numeric; baseline numeric; gain numeric;
    all_pass boolean; g_before numeric; g_after numeric; guard_bps numeric; threshold jsonb;
    band text; amount numeric; ids jsonb := identity_body->'beneficiaries'; num_ids integer;
    allocations jsonb; valuation_doc jsonb; value_digest text; receipt_digest text; basis_digest text;
    event_ordinal numeric; maxexact constant numeric := 9007199254740991;
begin
    perform expansion_assert(policy->>'schema'='lts.expansion.policy.v1' and policy->>'mode'='synthetic-shadow-only'
        and policy->>'baseRevision'='7b89561ebeec8b0fd1d224c8a0363128371f9de8'
        and policy->>'registryDigest'=r_digest and registry->>'schema'='lts.expansion.registry.v1'
        and approval->'body'->>'policyDigest'=p_digest and approval->'body'->>'registryDigest'=r_digest
        and approval->'body'->>'qualification'='synthetic-only','unapproved expansion policy/registry');
    perform expansion_assert(jsonb_typeof(packet)='object' and (select count(*) from jsonb_object_keys(packet))=6
        and packet ?& array['frontier','outcome','clock','comparison','identity','accounting'], 'invalid expansion packet');
    perform expansion_assert((select count(distinct value) from jsonb_array_elements_text(jsonb_build_array(approval->>'issuer',
        packet->'frontier'->>'issuer',packet->'outcome'->>'issuer',packet->'clock'->>'issuer',
        packet->'comparison'->>'issuer',packet->'identity'->>'issuer',packet->'accounting'->>'issuer',cut->>'issuer'))) = 8,
        'expansion receipt role aliases');
    select value into strict d from jsonb_array_elements(registry->'domains')
        where expansion_hash(jsonb_build_array('lts.expansion.domain.v1',value))=frontier->>'domainDigest';
    category := d->>'category'; engine := expansion_engine(category);
    perform expansion_assert(engine is not null and expansion_digest(d->>'anchorDigest')
        and expansion_digest(d->>'accountingScopeDigest') and expansion_digest(d->>'contextDigest')
        and expansion_digest(d->>'baselineArtifactDigest') and coalesce(d->>'targetId','') ~ '^[A-Za-z0-9][A-Za-z0-9_.:''-]{0,159}$',
        'invalid expansion domain');
    select value into strict rule from jsonb_array_elements(policy->'rules') where value->>'category'=category;
    perform expansion_assert(frontier->>'registryDigest'=r_digest and frontier->>'cutId'=cut->'body'->>'cutId'
        and frontier->'before'=d->'before' and frontier->>'baselineArtifactDigest'=d->>'baselineArtifactDigest'
        and frontier->>'contextDigest'=d->>'contextDigest' and outcome->>'domainDigest'=frontier->>'domainDigest'
        and outcome->>'frontierDigest'=f_digest and outcome->>'contextDigest'=d->>'contextDigest'
        and expansion_digest(outcome->>'candidateArtifactDigest') and outcome->>'candidateArtifactDigest'<>d->>'baselineArtifactDigest'
        and expansion_digest(outcome->>'claimDigest') and expansion_digest(outcome->>'verificationDigest'), 'unbound expansion comparison');
    event_ordinal := expansion_int(outcome->'eventOrdinal',1,maxexact);
    perform expansion_assert(event_ordinal >= expansion_int(policy->'effectiveFrom',1,maxexact)
        and event_ordinal < expansion_int(policy->'effectiveBefore',1,maxexact)
        and event_ordinal > expansion_int(d->'registeredOrdinal',1,maxexact)
        and clock_body->'eventOrdinal'=outcome->'eventOrdinal' and clock_body->>'subjectDigest'=o_digest
        and clock_body->>'clockDomainDigest'=policy->>'clockDomainDigest', 'unbound expansion effective time');
    achievement := comparison->>'achievementDigest';
    perform expansion_assert(expansion_digest(achievement) and comparison->>'outcomeDigest'=o_digest
        and comparison->>'frontierDigest'=f_digest and identity_body->>'outcomeDigest'=o_digest
        and identity_body->>'comparisonDigest'=x_digest and identity_body->'observedActors'=outcome->'observedActors'
        and expansion_digest(identity_body->>'ownershipWitnessDigest'), 'unbound expansion effect or identity');
    perform expansion_assert(expansion_units(d->'units') and expansion_units(d->'before')
        and (d->'units') @> (d->'before') and expansion_units(comparison->'attained'), 'invalid expansion unit domain');
    for raw in select value from jsonb_array_elements_text(comparison->'attained') loop
        if (d->'units') ? raw then attained := attained || jsonb_build_array(raw);
        else
            select value->'units' into strict mapped from jsonb_array_elements(d->'aliases') where value->>'alias'=raw;
            perform expansion_assert(expansion_units(mapped) and jsonb_array_length(mapped)>0 and (d->'units') @> mapped,'unverified expansion unit alias');
            attained := attained || mapped;
        end if;
    end loop;
    perform expansion_assert(attained @> (d->'before'),'lost expansion baseline');
    select coalesce(jsonb_agg(u order by u collate "C"),'[]'::jsonb) into units
        from (select distinct value u from jsonb_array_elements_text(attained) where not ((d->'before') ? value)) q;
    n := jsonb_array_length(units);
    perform expansion_assert(n between 1 and 64,'no verified expansion increment');
    if engine like 'metric:%' then
        m := d->'metric'; measure := comparison->'measurements';
        perform expansion_assert(m->>'metric'=split_part(engine,':',2) and m->>'direction'=split_part(engine,':',3)
            and measure->>'protocolDigest'=m->>'protocolDigest' and expansion_digest(m->>'protocolDigest')
            and jsonb_array_length(m->'pairIds') between 3 and 9
            and jsonb_array_length(measure->'pairs')=jsonb_array_length(m->'pairIds'), 'invalid expansion metric protocol');
        perform expansion_assert((select array_agg(value->>'metric' order by (value->>'metric') collate "C") from jsonb_array_elements(m->'guardrails')) =
            case category when 'E01' then array['checker_cpu','peak_memory'] when 'E03' then array['checker_cpu','throughput']
            when 'E04' then array['checker_cpu','failed_tasks','peak_memory'] when 'E05' then array['checker_cpu','peak_memory']
            when 'F04' then array['incorrect_tasks'] when 'F07' then array['failed_tasks','tail_latency','throughput']
            when 'F09' then array['incorrect_tasks'] end, 'expansion resource guard set changed');
        seen_runs := array(select value from jsonb_array_elements_text(m->'baselineRunIds'));
        perform expansion_assert(cardinality(seen_runs)=jsonb_array_length(m->'pairIds')
            and cardinality(seen_runs)=(select count(distinct u) from unnest(seen_runs) u)
            and not exists(select from unnest(seen_runs) u where not expansion_digest(u)), 'invalid expansion baseline runs');
        for index_i in 0..jsonb_array_length(m->'pairIds')-1 loop
            pair := measure->'pairs'->index_i;
            perform expansion_assert(pair->>'pairId'=m->'pairIds'->>index_i and pair->>'baselineRunId'=m->'baselineRunIds'->>index_i
                and pair->'baseline'=m->'baseline'->index_i and expansion_digest(pair->>'candidateRunId')
                and not (pair->>'candidateRunId'=any(seen_runs)) and pair->>'baselineArtifactDigest'=d->>'baselineArtifactDigest'
                and pair->>'candidateArtifactDigest'=outcome->>'candidateArtifactDigest' and pair->>'contextDigest'=d->>'contextDigest'
                and jsonb_array_length(pair->'guards')=jsonb_array_length(m->'guardrails'),'invalid expansion matched sample');
            seen_runs := array_append(seen_runs,pair->>'candidateRunId');
            baseline := expansion_int(pair->'baseline',0,maxexact); candidate := expansion_int(pair->'candidate',0,maxexact);
            for index_j in 0..jsonb_array_length(m->'guardrails')-1 loop
                guard := m->'guardrails'->index_j; sample := pair->'guards'->index_j;
                perform expansion_assert(sample->>'metric'=guard->>'metric' and sample->'baseline'=guard->'baseline'->index_i
                    and guard->>'direction'=case when guard->>'metric'='throughput' then 'up' else 'down' end,'invalid expansion guard binding');
                g_before := expansion_int(sample->'baseline',0,maxexact); g_after := expansion_int(sample->'candidate',0,maxexact);
                guard_bps := expansion_int(guard->'maxRegressionBps',0,10000);
                perform expansion_assert(case when guard->>'direction'='down' then g_after*10000<=g_before*(10000+guard_bps)
                    else g_after*10000>=g_before*(10000-guard_bps) end,'expansion guardrail failed');
            end loop;
        end loop;
        for milestone in select value from jsonb_array_elements(m->'milestones') loop
            perform expansion_assert(expansion_digest(milestone->>'unit') and (d->'units') ? (milestone->>'unit')
                and not ((d->'before') ? (milestone->>'unit')),'invalid expansion milestone');
            if category='E01' then perform expansion_assert(expansion_int(milestone->'minimumAbsolute',1,maxexact)>=20 and expansion_int(milestone->'minimumRelativeBps',0,1000000)>=500,'expansion legacy proof-length floor'); end if;
            all_pass := true;
            for pair in select value from jsonb_array_elements(measure->'pairs') loop
                baseline := expansion_int(pair->'baseline',0,maxexact); candidate := expansion_int(pair->'candidate',0,maxexact);
                gain := case when m->>'direction'='down' then baseline-candidate else candidate-baseline end;
                all_pass := all_pass and gain>=expansion_int(milestone->'minimumAbsolute',1,maxexact)
                    and 10000*gain>=baseline*expansion_int(milestone->'minimumRelativeBps',0,1000000);
            end loop;
            if all_pass then derived := derived || jsonb_build_array(milestone->>'unit'); end if;
        end loop;
    elsif engine='bound' then
        m := d->'bound'; measure := comparison->'details'->'bound';
        perform expansion_assert(measure->>'direction'=m->>'direction' and m->>'direction' in ('lower','upper')
            and measure->'oldNumerator'=m->'oldNumerator' and measure->'denominator'=m->'denominator'
            and measure->>'unitDigest'=m->>'unitDigest' and expansion_int(m->'denominator',1,maxexact)>0,
            'invalid expansion bound comparison');
        baseline := expansion_int(m->'oldNumerator',-maxexact,maxexact); candidate := expansion_int(measure->'newNumerator',-maxexact,maxexact);
        gain := case when m->>'direction'='lower' then candidate-baseline else baseline-candidate end;
        for milestone in select value from jsonb_array_elements(m->'milestones') loop
            if gain>=expansion_int(milestone->'minimumAbsolute',1,maxexact) then derived := derived || jsonb_build_array(milestone->>'unit'); end if;
        end loop;
    else
        perform expansion_assert(d->'metric'='null'::jsonb and d->'bound'='null'::jsonb and comparison->'measurements'='null'::jsonb,'unexpected expansion measurement');
        derived := units;
    end if;
    perform expansion_assert((select coalesce(jsonb_agg(value order by value collate "C"),'[]'::jsonb) from jsonb_array_elements_text(derived))=units,
        'expansion measured delta differs from verified canonical units');
    if n>=expansion_int(rule->'exceptionalFrom',2,65) then
        band := 'exceptional'; amount := 2000+(n-(rule->>'exceptionalFrom')::integer+1)*expansion_int(rule->'exceptionalRateMinor',1,maxexact);
    else
        select value into strict threshold from jsonb_array_elements(rule->'thresholds') where expansion_int(value->'minimumUnits',1,64)<=n
            order by (value->>'minimumUnits')::integer desc limit 1;
        band := threshold->>'band'; amount := case band when 'limited' then 50 when 'substantive' then 300 when 'material' then 1000 when 'major' then 2000 end;
    end if;
    perform expansion_assert(amount between 1 and maxexact,'expansion amount outside exact range');
    perform expansion_assert(jsonb_typeof(ids)='array','invalid expansion beneficiaries');
    num_ids := jsonb_array_length(ids);
    perform expansion_assert(num_ids between 1 and 50 and num_ids<=amount
        and identity_body->>'ownership'=case when num_ids=1 then 'sole' else 'joint-equal-complete' end
        and not exists(select from jsonb_array_elements_text(ids) x where x !~ '^github:[1-9][0-9]{0,19}$'
            or (length(x)=27 and x collate "C">'github:18446744073709551615' collate "C"))
        and ids=(select jsonb_agg(x order by x collate "C") from (select distinct value x from jsonb_array_elements_text(ids)) q),
        'invalid expansion canonical beneficiary set');
    work := 'expanded:' || expansion_hash(jsonb_build_array('lts.expansion.effect.v1',d->>'anchorDigest'));
    select jsonb_agg(jsonb_build_object('beneficiaryId',beneficiary,
        'entitlementId',expansion_hash(jsonb_build_array('lts.expansion.entitlement.v1',work,beneficiary)),
        'minor',(amount::bigint / num_ids)+case when position<=mod(amount::bigint,num_ids) then 1 else 0 end) order by position)
        into allocations from jsonb_array_elements_text(ids) with ordinality s(beneficiary,position);
    valuation_doc := jsonb_build_object('policyId','lts-expansion-shadow','policyRevision',policy->>'revision','policyDigest',p_digest,
        'ruleId','expansion-'||lower(category)||'-v1','workId',work,'purposeId','expanded-recognition-shadow',
        'achievementDigest',achievement,'newUnits',units,'band',band,'amountMinor',amount::bigint,'allocations',allocations,
        'evidenceDigest',expansion_hash(jsonb_build_array(ap_digest,f_digest,o_digest,clock_digest,x_digest,i_digest)));
    value_digest := expansion_hash(valuation_doc);
    perform expansion_assert(accounting=jsonb_build_object('workId',work,'achievementDigest',achievement,'candidateDigest',value_digest,
        'policyDigest',p_digest,'accountingScopeDigest',d->>'accountingScopeDigest','cutId',cut->'body'->>'cutId','disposition','clear'),
        'expansion accounting receipt does not bind exact computed value');
    receipt_digest := expansion_hash(jsonb_build_array('lts.expansion.packet.v1',packet));
    basis_digest := expansion_hash(jsonb_build_array('lts.expansion.basis.v1',work,achievement,p_digest,units,band,amount::bigint,allocations));
    return jsonb_build_object('category',category,'targetId',d->>'targetId','receiptDigest',receipt_digest,
        'valuationDigest',value_digest,'basisDigest',basis_digest,'accountingReceiptDigest',a_digest,
        'accountingScopeDigest',d->>'accountingScopeDigest','valuation',valuation_doc);
end $$;

create function lts_automated_points.register_expansion_policy(policy_wire text, registry_wire text,
    approval_wire text, expected_approval text) returns text
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare p jsonb; r jsonb; a jsonb; d text; old expansion_policies;
begin
    perform require_mathematical_custody();
    perform pg_advisory_xact_lock(270320,1);
    perform expansion_assert(octet_length(policy_wire) between 1 and 262144
        and octet_length(registry_wire) between 1 and 2097152 and octet_length(approval_wire) between 1 and 65536,'expansion policy wire bounds');
    p := policy_wire::jsonb; r := registry_wire::jsonb; a := approval_wire::jsonb;
    d := math_hash(policy_wire);
    perform expansion_assert(expansion_canonical(p)=policy_wire and expansion_canonical(r)=registry_wire and expansion_canonical(a)=approval_wire
        and p->>'schema'='lts.expansion.policy.v1' and p->>'mode'='synthetic-shadow-only'
        and p->>'baseRevision'='7b89561ebeec8b0fd1d224c8a0363128371f9de8'
        and p->>'revision' ~ '^[a-z0-9][a-z0-9.-]{0,79}$' and r->>'schema'='lts.expansion.registry.v1'
        and p->>'registryDigest'=math_hash(registry_wire) and expansion_fact_digest(a,'expansion-calibration')=expected_approval
        and a->'body'->>'policyDigest'=d and a->'body'->>'registryDigest'=p->>'registryDigest'
        and a->'body'->>'qualification'='synthetic-only' and expansion_digest(a->'body'->>'validationDigest')
        and expansion_digest(a->'body'->>'authorizationDigest') and jsonb_array_length(p->'rules') between 1 and 45
        and jsonb_array_length(r->'domains') between 1 and 128
        and expansion_int(p->'effectiveFrom',1,9007199254740991)<expansion_int(p->'effectiveBefore',1,9007199254740991),
        'unapproved synthetic expansion policy');
    perform expansion_assert(not exists(select from jsonb_array_elements(p->'rules') x where expansion_engine(x->>'category') is null)
        and (select count(distinct x->>'category') from jsonb_array_elements(p->'rules') x)=jsonb_array_length(p->'rules'), 'unrecognized expansion rule');
    select * into old from expansion_policies e where e.digest=d;
    if found then
        perform expansion_assert((old.policy_wire,old.registry_wire,old.approval_digest,old.approval-'signature')
            is not distinct from (policy_wire,registry_wire,expected_approval,a-'signature'),'expansion policy approval is immutable');
        return d;
    end if;
    -- One independently approved normalization registry for this lab phase.
    -- Cross-registry equivalence is NOT implied by a new policy revision.
    perform expansion_assert(not exists(select from expansion_policies e where e.registry_wire<>register_expansion_policy.registry_wire
        or e.policy_wire::jsonb->>'revision'=p->>'revision'
        or ((e.policy_wire::jsonb->>'effectiveFrom')::numeric < (p->>'effectiveBefore')::numeric
            and (p->>'effectiveFrom')::numeric < (e.policy_wire::jsonb->>'effectiveBefore')::numeric)),
        'expansion registry or policy interval conflict');
    insert into expansion_policies values(d,policy_wire,registry_wire,expected_approval,a);
    return d;
end $$;

-- Inventory the actual prior local original pools, including their complete
-- retained lineage. A custodian must map each independently to a normalized
-- compensated effect. SQL never infers mathematical equivalence from bytes.
create function lts_automated_points.expansion_incumbents() returns jsonb
language plpgsql stable security definer set search_path = pg_catalog, lts_automated_points set timezone='UTC' as $$
declare result jsonb;
begin
    perform require_shadow();
    perform expansion_assert((select count(*) from (select 1 from movements limit 4097) s)<=4096
        and (select count(*) from (select 1 from contribution_points_v1.events limit 4097) s)<=4096,'expansion incumbent census exceeds local bound');
    select coalesce(jsonb_agg(item order by (item->>'sourceKind') collate "C",(item->>'sourceId') collate "C"),'[]'::jsonb) into result from (
        select jsonb_build_object('sourceKind','automated','sourceId',m.digest,'sourceDigest',math_hash((
            select jsonb_agg(jsonb_build_array(to_jsonb(k),to_jsonb(v),to_jsonb(a)) order by k.sequence)::text
            from movements k join valuations v on v.digest=k.valuation_digest join authorizations a on a.id=k.authorization_id
            where (k.work_id,k.purpose_id)=(m.work_id,m.purpose_id)))) item
        from movements m where m.previous_movement_digest is null and m.purpose_id<>'expanded-recognition-shadow'
        union all
        select jsonb_build_object('sourceKind','legacy029','sourceId',p.id,'sourceDigest',math_hash(jsonb_build_array(to_jsonb(p),(
            select coalesce(jsonb_agg(to_jsonb(e) order by e.position),'[]'::jsonb) from contribution_points_v1.events e
            where (e.work_id,e.basis)=(p.work_id,p.basis)),(
            select coalesce(jsonb_agg(to_jsonb(t) order by t.beneficiary collate "C"),'[]'::jsonb) from contribution_points_v1.entitlements t
            where (t.work_id,t.basis)=(p.work_id,p.basis)))::text))
        from contribution_points_v1.pools p
    ) q;
    perform expansion_assert(jsonb_array_length(result)<=64,'expansion incumbent census exceeds prior-cut bound');
    return result;
end $$;
create function lts_automated_points.expansion_prior_from_valuation(v jsonb) returns jsonb
language sql immutable set search_path = pg_catalog, lts_automated_points as $$
    select jsonb_build_object('workId',v->>'workId','achievementDigest',v->>'achievementDigest','newUnits',v->'newUnits',
        'basisDigest',expansion_hash(jsonb_build_array('lts.expansion.basis.v1',v->>'workId',v->>'achievementDigest',
        v->>'policyDigest',v->'newUnits',v->>'band',v->'amountMinor',v->'allocations')))
$$;

-- The external custodian independently verifies signatures, grants, the exact
-- processor census and coverage/correction decisions before invoking this
-- function. No role may activate an arbitrary contributor-supplied digest.
create function lts_automated_points.activate_expansion_cut(input_wire text, expected_digest text,
    coverage_wire text, expected_coverage text) returns bigint
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    bundle jsonb; coverage jsonb; plan jsonb; cut jsonb; body jsonb; p jsonb; r jsonb;
    policy expansion_policies; state expansion_state; prev expansion_cuts; item jsonb; prior_item jsonb;
    packet_item jsonb; computed jsonb; origin expansion_origins; binding expansion_incumbent_bindings;
    work text; unit text; prior_movement text; current_value jsonb; current_movement text;
    members jsonb; incumbents jsonb; new_generation bigint; entry_count integer; amount_total numeric;
    beneficiary_totals jsonb; incumbent_count integer;
begin
    perform require_shadow();
    perform 1 from lts_recognition_shadow_control.scope where singleton for share;
    perform pg_advisory_xact_lock(270311,0);
    perform require_mathematical_custody();
    perform expansion_assert(octet_length(input_wire) between 1 and 16777216 and math_hash(input_wire)=expected_digest
        and octet_length(coverage_wire) between 1 and 1048576 and math_hash(coverage_wire)=expected_coverage,'expansion cut bytes not pinned');
    bundle := input_wire::jsonb; coverage := coverage_wire::jsonb;
    perform expansion_assert(expansion_canonical(bundle)=input_wire and expansion_canonical(coverage)=coverage_wire
        and bundle->>'schema'='lts.expansion.journal-input.v1' and bundle->>'mode'='synthetic-shadow-only'
        and coverage->>'schema'='lts.expansion.coverage.v1' and jsonb_typeof(coverage->'incumbents')='array'
        and jsonb_typeof(coverage->'corrections')='array' and jsonb_array_length(coverage->'incumbents')<=64
        and jsonb_array_length(coverage->'corrections')<=64,'invalid expansion custody input');
    select * into strict state from expansion_state where singleton;
    select * into prev from expansion_cuts where digest=expected_digest;
    if found then
        perform expansion_assert(state.active_cut=expected_digest and prev.coverage_digest=expected_coverage,'retired or changed expansion cut');
        return prev.generation;
    end if;
    plan := bundle->'plan'; cut := bundle->'cut'; body := cut->'body';
    select * into strict policy from expansion_policies ep where ep.digest=plan->>'policyDigest';
    perform expansion_assert(bundle->>'policyWire'=policy.policy_wire and bundle->>'registryWire'=policy.registry_wire
        and expansion_fact_digest(bundle->'approval','expansion-calibration')=policy.approval_digest
        and expansion_hash(plan)=bundle->>'planDigest' and plan->>'schema'='lts.expansion.nonposting-plan.v1'
        and plan->>'mode'='synthetic-nonposting' and plan->'earned'='false'::jsonb
        and plan->'issuanceEnabled'='false'::jsonb and plan->'postingAuthorized'='false'::jsonb
        and plan->>'registryDigest'=math_hash(policy.registry_wire) and body->>'policyDigest'=policy.digest
        and body->>'registryDigest'=plan->>'registryDigest' and body->'complete'='true'::jsonb
        and expansion_digest(body->>'cutId') and expansion_digest(plan->>'sourceCutDigest')
        and plan->>'sourceCutDigest'=body->>'processorCutDigest'
        and plan->>'reviewCutDigest'=expansion_fact_digest(cut,'expansion-complete-cut'), 'unbound expansion plan or cut');
    p := policy.policy_wire::jsonb; r := policy.registry_wire::jsonb;
    perform expansion_assert(jsonb_typeof(bundle->'packets')='array' and jsonb_array_length(bundle->'packets') between 1 and 256
        and jsonb_typeof(plan->'entries')='array' and jsonb_array_length(plan->'entries')<=256
        and jsonb_typeof(body->'prior')='array' and jsonb_array_length(body->'prior')<=64,'expansion membership bound');
    for packet_item in select value from jsonb_array_elements(bundle->'packets') loop
        perform expansion_assert(packet_item->>'receiptDigest'=expansion_hash(jsonb_build_array('lts.expansion.packet.v1',packet_item->'packet')),
            'expansion packet digest changed');
    end loop;
    select jsonb_agg(value->>'receiptDigest' order by (value->>'receiptDigest') collate "C") into members from jsonb_array_elements(bundle->'packets');
    perform expansion_assert(expansion_units(members,256) and members=body->'members'
        and expansion_units(body->'unresolvedAchievements',256),'incomplete expansion receipt cut');
    perform expansion_assert(jsonb_typeof(plan->'dispositions')='array' and
        (select jsonb_agg(value->>'receiptDigest' order by (value->>'receiptDigest') collate "C") from jsonb_array_elements(plan->'dispositions'))=members,
        'incomplete expansion disposition census');
    perform expansion_assert((select count(*) from jsonb_array_elements(plan->'dispositions') where value->>'status'='hypothetical')=jsonb_array_length(plan->'entries'),
        'expansion positive disposition mismatch');
    -- This disposable phase cannot silently ignore pending legacy work.
    perform expansion_assert(not exists(select from contribution_points_v1.events e where not exists(
        select from contribution_points_v1.pools pool where (pool.work_id,pool.basis)=(e.work_id,e.basis))),
        'unmapped legacy obligations in expansion shadow');
    incumbents := expansion_incumbents(); incumbent_count := jsonb_array_length(incumbents);
    perform expansion_assert(jsonb_array_length(coverage->'incumbents')=incumbent_count,'incomplete expansion incumbent census');
    insert into expansion_cuts(digest,input_wire,coverage_digest,coverage) values(expected_digest,input_wire,expected_coverage,coverage)
        returning generation into new_generation;
    -- Prior coverage is append-only. Current booked expansion originals must
    -- be carried in this cut, except an explicitly bound ownership correction.
    for prior_item in select value from jsonb_array_elements(body->'prior') loop
        work := prior_item->>'workId';
        perform expansion_assert(jsonb_typeof(prior_item)='object' and (select count(*) from jsonb_object_keys(prior_item))=4
            and work ~ '^[a-z][a-z0-9_-]{0,31}:[a-f0-9]{64}$' and expansion_digest(prior_item->>'achievementDigest')
            and expansion_digest(prior_item->>'basisDigest') and expansion_units(prior_item->'newUnits')
            and jsonb_array_length(prior_item->'newUnits')>0,'invalid prior expansion coverage');
        select * into origin from expansion_origins o where o.work_id=work;
        if found then
            select v.facts into strict current_value from movements m join valuations v on v.digest=m.valuation_digest
                where m.work_id=work and m.purpose_id='expanded-recognition-shadow' order by m.sequence desc limit 1;
            perform expansion_assert(expansion_prior_from_valuation(current_value)=prior_item,'prior expansion movement coverage changed');
        else
            perform expansion_assert(not exists(select from expansion_origins o where o.achievement_digest=prior_item->>'achievementDigest')
                and not exists(select from expansion_origin_units u where (prior_item->'newUnits') ? u.unit_digest),'prior overlaps booked expansion effect');
            insert into expansion_prior values(work,prior_item->>'achievementDigest',prior_item) on conflict(work_id) do nothing;
            perform expansion_assert(exists(select from expansion_prior e where e.work_id=work and e.prior=prior_item),'prior expansion coverage is immutable');
            for unit in select value from jsonb_array_elements_text(prior_item->'newUnits') loop
                insert into expansion_prior_units values(unit,work) on conflict(unit_digest) do nothing;
                perform expansion_assert(exists(select from expansion_prior_units u where u.unit_digest=unit and u.work_id=work),'overlapping prior unit coverage');
            end loop;
        end if;
    end loop;
    perform expansion_assert(not exists(select from expansion_prior e where not ((body->'prior') @> jsonb_build_array(e.prior))),
        'expansion cut omitted previously reserved coverage');
    for item in select value from jsonb_array_elements(coverage->'incumbents') loop
        work := item->'prior'->>'workId';
        perform expansion_assert((incumbents @> jsonb_build_array(item-'prior')) and (body->'prior') @> jsonb_build_array(item->'prior')
            and exists(select from expansion_prior e where e.work_id=work and e.prior=item->'prior'),'incumbent origin lacks exact independently normalized prior coverage');
        insert into expansion_incumbent_bindings values(item->>'sourceKind',item->>'sourceId',item->>'sourceDigest',work) on conflict(source_kind,source_id) do nothing;
        select * into strict binding from expansion_incumbent_bindings b where (b.source_kind,b.source_id)=(item->>'sourceKind',item->>'sourceId');
        perform expansion_assert((binding.source_digest,binding.work_id)=(item->>'sourceDigest',work),'incumbent effect mapping changed');
    end loop;
    perform expansion_assert((select count(*) from expansion_incumbent_bindings)=incumbent_count
        and (select count(distinct (value->>'sourceKind',value->>'sourceId')) from jsonb_array_elements(coverage->'incumbents'))=incumbent_count,
        'duplicate or omitted expansion incumbent origin');
    perform expansion_assert(not exists(select from expansion_incumbent_bindings b where not (incumbents @> jsonb_build_array(
        jsonb_build_object('sourceKind',b.source_kind,'sourceId',b.source_id,'sourceDigest',b.source_digest)))), 'incumbent ledger changed');
    for item in select value from jsonb_array_elements(plan->'entries') loop
        select value into strict packet_item from jsonb_array_elements(bundle->'packets') where value->>'receiptDigest'=item->>'receiptDigest';
        computed := expansion_expected(p,r,bundle->'approval',cut,packet_item->'packet');
        perform expansion_assert(item=computed and exists(select from jsonb_array_elements(plan->'dispositions') s
            where s->>'receiptDigest'=item->>'receiptDigest' and s->>'status'='hypothetical'), 'expansion valuation or allocation differs from verified comparison');
        work := computed->'valuation'->>'workId';
        perform expansion_assert(not ((body->'unresolvedEffects') ? work) and not ((body->'unresolvedAchievements') ? (computed->'valuation'->>'achievementDigest')),
            'unresolved expansion semantic overlap');
        perform expansion_assert(not exists(select from expansion_prior e where e.work_id=work or e.achievement_digest=computed->'valuation'->>'achievementDigest')
            and not exists(select from expansion_prior_units u where (computed->'valuation'->'newUnits') ? u.unit_digest), 'prior compensation overlaps expansion value');
        prior_movement := null;
        select value->>'previousMovementDigest' into prior_movement from jsonb_array_elements(coverage->'corrections') where value->>'workId'=work;
        select * into origin from expansion_origins o where o.work_id=work;
        if found then
            select m.digest,v.facts into strict current_movement,current_value from movements m join valuations v on v.digest=m.valuation_digest
                where m.work_id=work and m.purpose_id='expanded-recognition-shadow' order by m.sequence desc limit 1;
            perform expansion_assert(prior_movement=current_movement and origin.achievement_digest=computed->'valuation'->>'achievementDigest'
                and (current_value - ARRAY['allocations', 'evidenceDigest']::text[])
                    = ((computed->'valuation') - ARRAY['allocations', 'evidenceDigest']::text[])
                and current_value->'allocations'<>computed->'valuation'->'allocations'
                and current_value->>'evidenceDigest'<>computed->'valuation'->>'evidenceDigest', 'expansion correction must preserve exact original value and latest lineage');
        else
            perform expansion_assert(prior_movement is null and not exists(select from expansion_origins o where o.achievement_digest=computed->'valuation'->>'achievementDigest')
                and not exists(select from expansion_origin_units u where (computed->'valuation'->'newUnits') ? u.unit_digest), 'booked expansion achievement or unit overlap');
        end if;
        perform expansion_assert(not exists(select from jsonb_array_elements(body->'prior') e where e->>'workId'=work
            or e->>'achievementDigest'=computed->'valuation'->>'achievementDigest'
            or exists(select from jsonb_array_elements_text(e->'newUnits') u where (computed->'valuation'->'newUnits') ? u)), 'expansion entry overlaps cut prior');
        insert into expansion_cut_entries values(expected_digest,work,computed->'valuation'->>'achievementDigest',computed->>'valuationDigest',computed->>'accountingReceiptDigest',prior_movement,computed);
        for unit in select value from jsonb_array_elements_text(computed->'valuation'->'newUnits') loop
            insert into expansion_cut_units values(expected_digest,unit,work);
        end loop;
    end loop;
    perform expansion_assert((select count(*) from expansion_cut_entries e where e.cut_digest=expected_digest and e.previous_movement_digest is not null)
        =jsonb_array_length(coverage->'corrections') and (select count(distinct value->>'workId') from jsonb_array_elements(coverage->'corrections'))=jsonb_array_length(coverage->'corrections'),
        'unmatched expansion correction authorization');
    perform expansion_assert(not exists(select from expansion_origins o where not exists(select from expansion_cut_entries e
        where e.cut_digest=expected_digest and e.work_id=o.work_id and e.previous_movement_digest is not null)
        and not exists(select from jsonb_array_elements(body->'prior') e where e->>'workId'=o.work_id)), 'expansion cut omitted booked origin');
    select count(*),coalesce(sum((e.entry->'valuation'->>'amountMinor')::numeric),0) into entry_count,amount_total
        from expansion_cut_entries e where e.cut_digest=expected_digest;
    select coalesce(jsonb_agg(jsonb_build_object('beneficiaryId',actor,'minor',minor::text) order by actor collate "C"),'[]'::jsonb)
        into beneficiary_totals from (select share->>'beneficiaryId' actor,sum((share->>'minor')::numeric) minor
        from expansion_cut_entries e cross join lateral jsonb_array_elements(e.entry->'valuation'->'allocations') share
        where e.cut_digest=expected_digest group by actor) a;
    perform expansion_assert(plan->'entryCount'=to_jsonb(entry_count) and plan->>'hypotheticalMinor'=amount_total::text
        and plan->'beneficiaryTotals'=beneficiary_totals,'expansion plan conservation mismatch');
    update expansion_state set fenced=true,active_cut=expected_digest where singleton;
    return new_generation;
end $$;

create function lts_automated_points.withdraw_expansion_cut(expected_cut text) returns boolean
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
begin
    perform require_shadow();
    perform 1 from lts_recognition_shadow_control.scope where singleton for share;
    perform pg_advisory_xact_lock(270311,0);
    perform require_mathematical_custody();
    update expansion_state set active_cut=null where singleton and fenced and active_cut=expected_cut;
    return found;
    -- Fenced stays true. Only a fresh disposable lab or an independently
    -- designed cross-family handover can reopen the other writer paths.
end $$;

-- Keep frozen behavior as-is until the explicit expansion qualification cut.
-- In this lab, no incumbent writer can race a new expansion effect after the
-- census. This is deliberately NOT a live production cross-writer solution.
create function lts_automated_points.expansion_fence_incumbent() returns trigger
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
begin
    -- The existing legacy function retains its own disposable-mode guard.
    perform 1 from lts_recognition_shadow_control.scope where singleton for share;
    perform pg_advisory_xact_lock_shared(270311,0);
    if (select fenced from expansion_state where singleton) then
        raise exception 'incumbent shadow writer fenced for expansion qualification';
    end if;
    return new;
end $$;
create trigger zz_expansion_incumbent_events before insert on contribution_points_v1.events
    for each row execute function lts_automated_points.expansion_fence_incumbent();
create trigger zz_expansion_incumbent_pools before insert on contribution_points_v1.pools
    for each row execute function lts_automated_points.expansion_fence_incumbent();
create trigger zzzz_expansion_incumbent_movements before insert on lts_automated_points.movements
    for each row when (new.purpose_id <> 'expanded-recognition-shadow')
    execute function lts_automated_points.expansion_fence_incumbent();

-- Only the existing scorer role can record. The independently pinned cut
-- supplies the expected full twelve-field expansion wire, never an amount
-- parameter or a relabeled mathematical/E02 rule.
alter function lts_automated_points.record_valuation(text,text,text) rename to record_valuation_without_expansion;
revoke all on function lts_automated_points.record_valuation_without_expansion(text,text,text) from lts_automated_points_scorer;
create function lts_automated_points.record_valuation(payload_text text, claimed_digest text, previous_movement text default null)
returns jsonb language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare v jsonb; e expansion_cut_entries; old valuations; work text;
begin
    perform require_shadow();
    perform expansion_assert(octet_length(payload_text) between 1 and 65536 and math_hash(payload_text)=claimed_digest,'valuation bytes do not match claimed digest');
    v := payload_text::jsonb;
    if v->>'purposeId' is distinct from 'expanded-recognition-shadow' then
        return record_valuation_without_expansion(payload_text,claimed_digest,previous_movement);
    end if;
    work := v->>'workId';
    perform expansion_assert(work ~ '^expanded:[a-f0-9]{64}$','invalid expansion work key');
    perform pg_advisory_xact_lock(270292,hashtext(work||chr(31)||'expanded-recognition-shadow'));
    perform require_mathematical_custody();
    select * into strict e from expansion_cut_entries c where c.cut_digest=(select active_cut from expansion_state where singleton)
        and c.work_id=work and c.valuation_digest=claimed_digest;
    perform expansion_assert(v=e.entry->'valuation' and expansion_canonical(v)=payload_text
        and previous_movement is not distinct from e.previous_movement_digest,'expansion writer differs from exact independently computed cut');
    select * into old from valuations where digest=claimed_digest;
    if found then
        perform expansion_assert((old.payload,old.previous_movement_digest) is not distinct from (payload_text,previous_movement),'expansion valuation replay changed');
        return jsonb_build_object('status','exact_replay','valuationDigest',claimed_digest,'earned',false);
    end if;
    insert into valuations values(claimed_digest,payload_text,work,'expanded-recognition-shadow',v,previous_movement);
    return jsonb_build_object('status','valuation_recorded','valuationDigest',claimed_digest,'earned',false);
end $$;

alter function lts_automated_points.require_semantic_binding(text,text) rename to require_binding_without_expansion;
create function lts_automated_points.require_semantic_binding(result_digest text,accounting_fact text) returns void
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
begin
    if not exists(select from valuations v where v.digest=result_digest and v.purpose_id='expanded-recognition-shadow') then
        perform require_binding_without_expansion(result_digest,accounting_fact);
        return;
    end if;
    perform require_mathematical_custody();
    perform expansion_assert(exists(select from expansion_cut_entries e join valuations v on v.digest=e.valuation_digest
        where e.cut_digest=(select active_cut from expansion_state where singleton) and e.valuation_digest=result_digest
        and e.accounting_digest=accounting_fact and v.facts=e.entry->'valuation'
        and v.previous_movement_digest is not distinct from e.previous_movement_digest), 'exact expansion accounting binding for active cut required');
end $$;

-- Bind existing authorization to the exact active cut. Even a byte-identical
-- entry in a later cut requires fresh authorization. No additional writer role.
create function lts_automated_points.pin_expansion_authorization() returns trigger
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare e expansion_cut_entries;
begin
    if exists(select from valuations v where v.digest=new.valuation_digest and v.purpose_id='expanded-recognition-shadow') then
        perform require_semantic_binding(new.valuation_digest,new.evidence_digest);
        select * into strict e from expansion_cut_entries c where c.cut_digest=(select active_cut from expansion_state where singleton)
            and c.valuation_digest=new.valuation_digest and c.accounting_digest=new.evidence_digest;
        perform expansion_assert(new.previous_movement_digest is not distinct from e.previous_movement_digest,'expansion authorization lineage changed');
        insert into expansion_authorization_cuts values(new.id,e.cut_digest,e.work_id);
    end if;
    return new;
end $$;
create trigger expansion_pin_authorization after insert on lts_automated_points.authorizations
    for each row execute function lts_automated_points.pin_expansion_authorization();

-- 043's E02 trigger must not interpret an expansion receipt as an E02 pair.
-- The original mathematical triggers and final shadow release trigger remain.
drop trigger zz_recognition_semantic_movement on lts_automated_points.movements;
create trigger zz_recognition_semantic_movement before insert on lts_automated_points.movements
    for each row when (new.purpose_id not in ('mathematical:verified-impact','expanded-recognition-shadow'))
    execute function lts_automated_points.check_semantic_movement();
create function lts_automated_points.check_expansion_movement() returns trigger
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    permit authorizations; e expansion_cut_entries; binding expansion_authorization_cuts;
    origin expansion_origins; v jsonb; previous_value jsonb; u text; actor text;
    old_minor numeric; next_minor numeric; accumulated numeric; positive_history numeric;
begin
    select * into strict permit from authorizations a where a.id=new.authorization_id;
    perform require_semantic_binding(new.valuation_digest,permit.evidence_digest);
    -- The normal apply_shadow path already holds result/pair and custody
    -- locks. Serialize expansion originals/units and bigint projection headroom.
    perform pg_advisory_xact_lock(270320,2);
    select * into strict binding from expansion_authorization_cuts a where a.authorization_id=new.authorization_id;
    perform expansion_assert(binding.cut_digest=(select active_cut from expansion_state where singleton) and binding.work_id=new.work_id,
        'stale expansion cut authorization');
    select * into strict e from expansion_cut_entries c where (c.cut_digest,c.work_id)=(binding.cut_digest,binding.work_id);
    select facts into strict v from valuations where digest=new.valuation_digest;
    perform expansion_assert(v=e.entry->'valuation' and new.valuation_digest=e.valuation_digest
        and new.previous_movement_digest is not distinct from e.previous_movement_digest
        and permit.expires_at>clock_timestamp() and permit.coverage='complete' and permit.overlap='clear'
        and not exists(select from lts_recognition_shadow_control.revoked_authorizations r where r.authorization_id=permit.id),
        'expired, revoked or changed expansion movement');
    perform expansion_assert(not exists(select from expansion_prior p where p.work_id=new.work_id or p.achievement_digest=e.achievement_digest)
        and not exists(select from expansion_prior_units x where (v->'newUnits') ? x.unit_digest), 'expansion movement overlaps prior coverage');
    if new.previous_movement_digest is null then
        insert into expansion_origins values(new.work_id,e.achievement_digest,new.digest);
        for u in select value from jsonb_array_elements_text(v->'newUnits') loop
            insert into expansion_origin_units values(u,new.work_id);
        end loop;
        previous_value := jsonb_build_object('allocations','[]'::jsonb);
    else
        select * into strict origin from expansion_origins o where o.work_id=new.work_id;
        select pv.facts into strict previous_value from movements m join valuations pv on pv.digest=m.valuation_digest
            where m.digest=new.previous_movement_digest and (m.work_id,m.purpose_id)=(new.work_id,new.purpose_id);
        perform expansion_assert(origin.achievement_digest=e.achievement_digest
            and (previous_value-'allocations'-'evidenceDigest')=(v-'allocations'-'evidenceDigest')
            and (select coalesce(jsonb_agg(unit_digest order by unit_digest collate "C"),'[]'::jsonb) from expansion_origin_units x where x.work_id=new.work_id)=v->'newUnits',
            'expansion correction changed compensated value');
    end if;
    -- Existing projection amounts are bigint. Check the actual authoritative
    -- balances, not a possibly delayed projection, before reserving movement.
    -- The lab's 4096-row bound is technical, never a problem-level award cap.
    perform expansion_assert((select count(*) from (select 1 from movements limit 4097) s)<4096,'expansion journal local bound reached');
    for actor in select distinct value->>'beneficiaryId' from jsonb_array_elements((v->'allocations')||(previous_value->'allocations')) loop
        select coalesce(sum(d.delta_minor::numeric),0),coalesce(sum(greatest(d.delta_minor,0)::numeric),0)
            into accumulated,positive_history from movement_deltas d where d.beneficiary_id=actor;
        select coalesce(sum((value->>'minor')::numeric),0) into old_minor from jsonb_array_elements(previous_value->'allocations') where value->>'beneficiaryId'=actor;
        select coalesce(sum((value->>'minor')::numeric),0) into next_minor from jsonb_array_elements(v->'allocations') where value->>'beneficiaryId'=actor;
        perform expansion_assert(accumulated-old_minor+next_minor between 0 and 9223372036854775807
            and positive_history+greatest(next_minor-old_minor,0)<=9223372036854775807,'expansion projected integer range exceeded');
    end loop;
    perform expansion_assert(permit.expires_at>clock_timestamp(),'expansion authorization expired before movement');
    -- 031's existing AFTER INSERT trigger enqueues the same movement atomically.
    return new;
end $$;
create trigger zzzz_expansion_movement before insert on lts_automated_points.movements
    for each row when (new.purpose_id='expanded-recognition-shadow') execute function lts_automated_points.check_expansion_movement();

-- Restricted independent audit export. Not a public record or a publication
-- certificate. Original packets stay under the separate external custodian.
create function lts_automated_points.expansion_journal_export() returns jsonb
language plpgsql stable security definer set search_path = pg_catalog, lts_automated_points set timezone='UTC' as $$
declare result jsonb;
begin
    perform require_shadow();
    perform expansion_assert((select count(*) from (select 1 from movements limit 4097) s)<=4096,'expansion journal export bound');
    select jsonb_build_object(
        'mode','synthetic-shadow-only','earned',false,
        'movements',coalesce((select jsonb_agg(jsonb_build_object('sequence',m.sequence,'movementDigest',m.digest,
            'previousMovementDigest',m.previous_movement_digest,'workId',m.work_id,'purposeId',m.purpose_id,
            'valuationDigest',v.digest,'payload',v.payload,'scorerPrevious',v.previous_movement_digest,
            'authorization',to_jsonb(a),'cutDigest',b.cut_digest,'coverageDigest',c.coverage_digest,
            'outbox',to_jsonb(o),'entry',e.entry) order by m.sequence)
            from movements m join valuations v on v.digest=m.valuation_digest join authorizations a on a.id=m.authorization_id
            left join expansion_authorization_cuts b on b.authorization_id=a.id left join expansion_cuts c on c.digest=b.cut_digest
            left join expansion_cut_entries e on (e.cut_digest,e.work_id)=(b.cut_digest,b.work_id)
            left join lts_recognition_projection.outbox o on o.movement_sequence=m.sequence
            where m.purpose_id='expanded-recognition-shadow'),'[]'::jsonb),
        'activity',coalesce((select jsonb_agg(to_jsonb(a) order by a.movement_sequence,a.beneficiary_id collate "C")
            from lts_recognition_projection.beneficiary_activity a join movements m on m.sequence=a.movement_sequence
            where m.purpose_id='expanded-recognition-shadow'),'[]'::jsonb),
        'totals',coalesce((select jsonb_agg(to_jsonb(t) order by t.beneficiary_id collate "C")
            from lts_recognition_projection.beneficiary_totals t),'[]'::jsonb),
        'incumbents',expansion_incumbents(),
        'origins',coalesce((select jsonb_agg(to_jsonb(o) order by o.work_id collate "C") from expansion_origins o),'[]'::jsonb),
        'units',coalesce((select jsonb_agg(to_jsonb(u) order by u.unit_digest collate "C") from expansion_origin_units u),'[]'::jsonb),
        'fenced',(select fenced from expansion_state where singleton),
        'activeCut',(select active_cut from expansion_state where singleton)) into result;
    return result;
end $$;

-- Extend the frozen external-checkpoint commitment. All new private tables,
-- including active-cut and prior reservations, are part of restore custody.
alter function lts_automated_points.strict_journal_digest() rename to strict_journal_digest_without_expansion;
create function lts_automated_points.strict_journal_digest() returns jsonb
language plpgsql stable security definer set search_path = pg_catalog, lts_automated_points set timezone='UTC' as $$
declare s jsonb := strict_journal_digest_without_expansion(); source regclass; n bigint; h text; pin jsonb := '{}'::jsonb;
begin
    if not (select fenced from expansion_state where singleton) and not exists(select from expansion_policies) then return s; end if;
    foreach source in array array['expansion_policies','expansion_cuts','expansion_state','expansion_prior','expansion_prior_units',
        'expansion_incumbent_bindings','expansion_cut_entries','expansion_cut_units','expansion_authorization_cuts',
        'expansion_origins','expansion_origin_units']::regclass[] loop
        execute format($query$ select count(*),math_hash(coalesce(string_agg(h,'' order by h collate "C"),''))
            from (select math_hash(to_jsonb(row_data)::text) h from %s row_data limit 4097) bounded $query$,source) into n,h;
        if n>4096 then raise exception 'expansion strict restore exceeds local table bound'; end if;
        pin := pin || jsonb_build_object(source::text,jsonb_build_array(n,h));
    end loop;
    pin := pin || jsonb_build_object('incumbentCensus',math_hash(expansion_incumbents()::text),
        'legacyEventDigest',math_hash(coalesce((select jsonb_agg(to_jsonb(e) order by e.position)::text from contribution_points_v1.events e),'[]')));
    return s || jsonb_build_object('journalDigest',math_hash((s->>'journalDigest')||':'||pin::text));
end $$;

revoke all on function lts_automated_points.expansion_assert(boolean,text),
    lts_automated_points.expansion_canonical(jsonb,integer), lts_automated_points.expansion_hash(jsonb),
    lts_automated_points.expansion_fact_digest(jsonb,text), lts_automated_points.expansion_digest(text),
    lts_automated_points.expansion_units(jsonb,integer), lts_automated_points.expansion_int(jsonb,numeric,numeric),
    lts_automated_points.expansion_engine(text), lts_automated_points.expansion_expected(jsonb,jsonb,jsonb,jsonb,jsonb),
    lts_automated_points.register_expansion_policy(text,text,text,text), lts_automated_points.expansion_incumbents(),
    lts_automated_points.expansion_prior_from_valuation(jsonb), lts_automated_points.activate_expansion_cut(text,text,text,text),
    lts_automated_points.withdraw_expansion_cut(text), lts_automated_points.expansion_fence_incumbent(),
    lts_automated_points.record_valuation(text,text,text), lts_automated_points.require_semantic_binding(text,text),
    lts_automated_points.pin_expansion_authorization(), lts_automated_points.check_expansion_movement(),
    lts_automated_points.expansion_journal_export(), lts_automated_points.strict_journal_digest() from public;
grant execute on function lts_automated_points.register_expansion_policy(text,text,text,text),
    lts_automated_points.activate_expansion_cut(text,text,text,text), lts_automated_points.withdraw_expansion_cut(text),
    lts_automated_points.expansion_incumbents() to lts_recognition_shadow_custodian;
grant execute on function lts_automated_points.record_valuation(text,text,text) to lts_automated_points_scorer;
grant execute on function lts_automated_points.expansion_journal_export() to lts_recognition_snapshot_reconciler;
commit;
