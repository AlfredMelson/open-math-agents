-- OPTIONAL local qualification ONLY, AFTER 046. One complete immutable
-- prospective cut in an EMPTY shadow journal. All native V3 migrations remain
-- unchanged. No general production exclusivity, corrections or cut rotation.
begin;
select lts_automated_points.require_shadow();
lock table lts_automated_points.movements,lts_automated_points.authorizations,lts_automated_points.valuations,
    contribution_points_v1.events,contribution_points_v1.pools in access exclusive mode;
do $$ begin
    if exists(select from lts_automated_points.movements) or exists(select from lts_automated_points.authorizations)
        or exists(select from lts_automated_points.valuations) or exists(select from contribution_points_v1.events)
        or exists(select from contribution_points_v1.pools) or exists(select from lts_automated_points.expansion_cuts) then
        raise exception 'unified qualification requires an empty disposable journal';
    end if;
end $$;
create table lts_automated_points.unified_cuts (
    digest text primary key, wire text not null, expansion_cut text not null references lts_automated_points.expansion_cuts(digest)
);
create table lts_automated_points.unified_state (
    singleton boolean primary key check(singleton), active_cut text references lts_automated_points.unified_cuts(digest)
);
insert into lts_automated_points.unified_state values(true,null);
create table lts_automated_points.unified_entries (
    cut_digest text not null references lts_automated_points.unified_cuts(digest),
    valuation_digest text not null references lts_automated_points.valuations(digest),
    work_id text not null, purpose_id text not null, achievement_digest text not null, accounting_digest text not null, entry jsonb not null,
    primary key(cut_digest,valuation_digest),unique(cut_digest,work_id),unique(cut_digest,achievement_digest)
);
create table lts_automated_points.unified_cut_units (
    cut_digest text not null, unit_digest text not null, valuation_digest text not null,
    primary key(cut_digest,unit_digest),foreign key(cut_digest,valuation_digest) references lts_automated_points.unified_entries(cut_digest,valuation_digest)
);
create table lts_automated_points.unified_authorizations (
    authorization_id text primary key references lts_automated_points.authorizations(id),
    cut_digest text not null, valuation_digest text not null,
    foreign key(cut_digest,valuation_digest) references lts_automated_points.unified_entries(cut_digest,valuation_digest)
);
create table lts_automated_points.unified_origins (
    achievement_digest text primary key, work_id text unique not null, valuation_digest text unique not null references lts_automated_points.valuations(digest),
    movement_digest text unique not null references lts_automated_points.movements(digest) deferrable initially deferred
);
create table lts_automated_points.unified_origin_units (
    unit_digest text primary key, achievement_digest text not null references lts_automated_points.unified_origins(achievement_digest)
);

-- Marginal E01 amounts may be between ordinary band denominations. Preserve
-- the old band rules; introduce an explicitly separate, bounded shadow rule.
-- One sealed comparison scope per fresh lab. No rotation or historical payout.
create table lts_automated_points.marginal_cuts (
    digest text primary key, wire text not null, expansion_cut text not null references lts_automated_points.expansion_cuts(digest)
);
create table lts_automated_points.marginal_entries (
    cut_digest text not null references lts_automated_points.marginal_cuts(digest),
    valuation_digest text primary key, accounting_digest text not null, work_id text unique not null, entry jsonb not null
);
create function lts_automated_points.marginal_cumulative(p jsonb,anchor numeric,best numeric) returns numeric
language plpgsql immutable set search_path=pg_catalog,lts_automated_points as $$
declare saved numeric:=anchor-best; threshold jsonb; result numeric:=0; rate numeric; exc numeric;
begin
    exc:=(p->>'exceptionalFromBps')::numeric;
    if saved*10000>=anchor*exc then
        perform expansion_assert(jsonb_typeof(p->'exceptionalRateMinorPerChar')='number','marginal Exceptional rate unresolved');
        rate:=expansion_int(p->'exceptionalRateMinorPerChar',1,9007199254740991);
        result:=2000+(saved-ceil(anchor*exc/10000)+1)*rate;
    else
        for threshold in select value from jsonb_array_elements(p->'thresholds') loop
            if saved>=(threshold->>'minimumChars')::numeric and saved*10000>=anchor*(threshold->>'minimumBps')::numeric then
                result:=(threshold->>'cumulativeMinor')::numeric;
            end if;
        end loop;
    end if;
    perform expansion_assert(result between 0 and 9007199254740991,'marginal amount outside exact range');
    return result;
end $$;
create function lts_automated_points.activate_marginal_cut(wire text,expected_digest text) returns boolean
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare doc jsonb; p jsonb; f jsonb; row_doc jsonb; s jsonb; m jsonb; o jsonb; threshold jsonb;
    active_expansion text; policy_digest text; frontier_digest text; effect text; scope_digest text;
    selection_digest text; source_digest text; measure_digest text; owner_digest text;
    work text; val jsonb; amount numeric; allocations jsonb; ids jsonb; n integer;
    anchor numeric; best numeric; old_best numeric; opening numeric; cumulative numeric; next_cumulative numeric;
    last_time numeric; previous_chars numeric:=20; previous_bps numeric:=0; idx integer:=0;
    effect_seen text[]:=array[]::text[]; artifacts jsonb:='{}'::jsonb; artifact text; units jsonb;
    valuation_digest text; accounting_digest text;
begin
    perform require_shadow();perform 1 from lts_recognition_shadow_control.scope where singleton for share;
    perform pg_advisory_xact_lock(270311,0);perform require_mathematical_custody();
    perform expansion_assert(wire is not null and octet_length(wire) between 1 and 2097152 and math_hash(wire)=expected_digest,'marginal wire digest changed');
    doc:=wire::jsonb;
    perform expansion_assert(expansion_canonical(doc)=wire and (select count(*) from jsonb_object_keys(doc))=8
        and doc->>'schema'='lts.e01.marginal-journal-input.v1' and doc->>'mode'='synthetic-shadow-only' and doc->'earned'='false'::jsonb
        and expansion_digest(doc->>'priorityCutDigest') and jsonb_typeof(doc->'rows')='array' and jsonb_array_length(doc->'rows') between 1 and 128,
        'invalid marginal cut');
    select active_cut into strict active_expansion from expansion_state where singleton and fenced;
    perform expansion_assert(active_expansion is not null and not exists(select from unified_cuts) and not exists(select from movements)
        and not exists(select from marginal_cuts),'marginal cut is immutable and requires fresh unified qualification');
    -- Prevent ordinary E01 plus marginal E01 competing within this one lab.
    perform expansion_assert(not exists(select from expansion_cut_entries e where e.cut_digest=active_expansion and e.entry->>'category'='E01'),
        'ordinary E01 and marginal E01 cannot coexist in this initial qualification');
    policy_digest:=expansion_fact_digest(doc->'policy','e01-marginal-policy');
    frontier_digest:=expansion_fact_digest(doc->'frontier','e01-complete-low-water-frontier');
    p:=doc->'policy'->'body';f:=doc->'frontier'->'body';scope_digest:=f->>'scopeDigest';
    perform expansion_assert((select count(*) from jsonb_object_keys(p))=5 and p->>'mode'='synthetic-shadow-only'
        and expansion_digest(p->>'metricDigest') and jsonb_typeof(p->'thresholds')='array' and jsonb_array_length(p->'thresholds')=4
        and (select count(*) from jsonb_object_keys(f))=12 and f->>'policyDigest'=policy_digest and f->>'metricDigest'=p->>'metricDigest'
        and f->'completeHistory'='true'::jsonb and f->>'targetId' ~ '^[A-Za-z0-9_][A-Za-z0-9_.:''-]{0,159}$'
        and not exists(select from unnest(array['scopeDigest','claimDigest','anchorArtifactDigest','bestPriorArtifactDigest','coverageDigest']) k where not expansion_digest(f->>k)),
        'marginal policy or historical low-water frontier unresolved');
    for threshold in select value from jsonb_array_elements(p->'thresholds') loop
        idx:=idx+1;
        perform expansion_assert((select count(*) from jsonb_object_keys(threshold))=3
            and expansion_int(threshold->'minimumChars',20,9007199254740991)>=previous_chars
            and expansion_int(threshold->'minimumBps',500,9999)>previous_bps
            and expansion_int(threshold->'cumulativeMinor',1,2000)=(array[50,300,1000,2000])[idx], 'invalid marginal threshold');
        previous_chars:=(threshold->>'minimumChars')::numeric;previous_bps:=(threshold->>'minimumBps')::numeric;
    end loop;
    perform expansion_assert(expansion_int(p->'exceptionalFromBps',500,9999)>previous_bps
        and (p->'exceptionalRateMinorPerChar'='null'::jsonb or expansion_int(p->'exceptionalRateMinorPerChar',1,9007199254740991)>0),'invalid marginal Exceptional conversion');
    anchor:=expansion_int(f->'anchorChars',1,9007199254740991);best:=expansion_int(f->'bestPriorChars',1,anchor);
    perform expansion_assert(f->>'anchorArtifactDigest'<>f->>'bestPriorArtifactDigest' or anchor=best,'marginal artifact length conflict');
    artifacts:=jsonb_build_object(f->>'anchorArtifactDigest',anchor,f->>'bestPriorArtifactDigest',best);
    opening:=marginal_cumulative(p,anchor,best);cumulative:=opening;last_time:=expansion_int(f->'through',0,9007199254740991);
    insert into marginal_cuts values(expected_digest,wire,active_expansion);
    for row_doc in select value from jsonb_array_elements(doc->'rows') loop
        s:=row_doc->'selection';effect:=row_doc->>'effectDigest';artifact:=s->>'artifactDigest';
        selection_digest:=expansion_hash(jsonb_build_array('lts.e01.priority-selection.v1',doc->>'priorityCutDigest',effect,s));
        measure_digest:=expansion_fact_digest(row_doc->'measurement','e01-verified-comparison');
        owner_digest:=expansion_fact_digest(row_doc->'ownership','e01-marginal-complete-ownership');
        m:=row_doc->'measurement'->'body';o:=row_doc->'ownership'->'body';ids:=o->'beneficiaries';
        perform expansion_assert((select count(*) from jsonb_object_keys(row_doc))=13 and expansion_digest(effect) and not(effect=any(effect_seen))
            and expansion_digest(artifact) and s->>'targetId'=f->>'targetId' and s->>'claimDigest'=f->>'claimDigest'
            and s->>'policyDigest'=policy_digest and expansion_int(s->'admittedFrom',1,9007199254740991)>last_time
            and expansion_int(s->'admittedThrough',1,9007199254740991)>=(s->>'admittedFrom')::numeric
            and selection_digest=row_doc->>'selectionDigest' and m->>'selectionDigest'=selection_digest and o->>'selectionDigest'=selection_digest
            and m->>'effectDigest'=effect and o->>'effectDigest'=effect and m->>'artifactDigest'=artifact and m->>'claimDigest'=f->>'claimDigest'
            and m->>'metricDigest'=p->>'metricDigest' and m->>'frontierDigest'=frontier_digest and (s->'verificationDigests') ? (m->>'verificationDigest')
            and m->'assurancePreserved'='true'::jsonb and m->'practicalBenefitVerified'='true'::jsonb
            and expansion_digest(m->>'comparisonWitnessDigest') and expansion_digest(o->>'witnessDigest') and jsonb_typeof(ids)='array'
            and jsonb_array_length(ids) between 1 and 50 and ids=(select jsonb_agg(a order by a collate "C") from (select distinct value a from jsonb_array_elements_text(ids)) q)
            and not exists(select from jsonb_array_elements_text(ids) a where a !~ '^github:[1-9][0-9]{0,19}$' or substring(a from 8)::numeric>18446744073709551615)
            and o->>'ownership'=case when jsonb_array_length(ids)=1 then 'sole' else 'joint-equal-complete' end,
            'marginal admission, ownership or exact measurement changed');
        last_time:=(s->>'admittedThrough')::numeric;effect_seen:=array_append(effect_seen,effect);
        perform expansion_assert(expansion_int(m->'normalizedChars',1,9007199254740991)>0
            and (not(artifacts ? artifact) or artifacts->artifact=m->'normalizedChars'),'marginal conflicting artifact length');
        artifacts:=artifacts||jsonb_build_object(artifact,m->'normalizedChars');
        old_best:=best;best:=least(best,(m->>'normalizedChars')::numeric);
        next_cumulative:=marginal_cumulative(p,anchor,best);amount:=next_cumulative-cumulative;cumulative:=next_cumulative;
        perform expansion_assert(amount>=0 and row_doc->'previousBestChars'=to_jsonb(old_best) and row_doc->'bestChars'=to_jsonb(best)
            and row_doc->'cumulativeMinor'=to_jsonb(cumulative) and row_doc->'marginalMinor'=to_jsonb(amount),'marginal low-water arithmetic differs');
        source_digest:=expansion_hash(jsonb_build_array('lts.e01.marginal-source.v1',policy_digest,frontier_digest,doc->>'priorityCutDigest',selection_digest,measure_digest,owner_digest));
        perform expansion_assert(row_doc->>'sourceDigest'=source_digest,'marginal source binding changed');
        if amount=0 then
            perform expansion_assert(row_doc->'valuation'='null'::jsonb and row_doc->'valuationDigest'='null'::jsonb and row_doc->'accountingDigest'='null'::jsonb,'zero increment cannot create a pool');
            continue;
        end if;
        n:=jsonb_array_length(ids);perform expansion_assert(amount>=n,'marginal positive allocation granularity');
        work:='e01m:'||expansion_hash(jsonb_build_array('lts.e01.marginal-work.v1',scope_digest,effect));
        units:=jsonb_build_array(expansion_hash(jsonb_build_array('lts.e01.marginal-length-interval.v1',scope_digest,old_best::bigint,best::bigint)));
        select jsonb_agg(jsonb_build_object('beneficiaryId',a,'entitlementId',expansion_hash(jsonb_build_array('lts.expansion.entitlement.v1',work,a)),
            'minor',amount::bigint/n+case when position<=mod(amount::bigint,n) then 1 else 0 end) order by position) into allocations
            from jsonb_array_elements_text(ids) with ordinality q(a,position);
        val:=jsonb_build_object('policyId','lts-e01-marginal-shadow','policyRevision','fixture-e01-marginal-v1','policyDigest',policy_digest,
            'ruleId','e01-marginal-cumulative-v1','workId',work,'purposeId','e01:marginal-shortening-shadow','band','marginal','amountMinor',amount::bigint,
            'evidenceDigest',source_digest,'achievementDigest',effect,'newUnits',units,'allocations',allocations);
        valuation_digest:=expansion_hash(val);accounting_digest:=expansion_hash(jsonb_build_array('lts.e01.marginal-accounting.v1',valuation_digest,source_digest,doc->>'priorityCutDigest'));
        perform expansion_assert(row_doc->'valuation'=val and row_doc->>'valuationDigest'=valuation_digest and row_doc->>'accountingDigest'=accounting_digest,'marginal valuation or allocation changed');
        insert into marginal_entries values(expected_digest,valuation_digest,accounting_digest,work,row_doc);
    end loop;
    perform expansion_assert(doc->'totalMarginalMinor'=to_jsonb(cumulative-opening),'marginal cumulative conservation mismatch');
    return true;
end $$;
-- Retain all original scorer and binding checks for other families.
alter function lts_automated_points.record_valuation(text,text,text) rename to record_valuation_before_marginal;
revoke execute on function lts_automated_points.record_valuation_before_marginal(text,text,text) from lts_automated_points_scorer;
create function lts_automated_points.record_valuation(payload_text text,claimed_digest text,previous_movement text default null) returns jsonb
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare v jsonb; e marginal_entries; old valuations;
begin
    perform require_shadow();perform expansion_assert(payload_text is not null and octet_length(payload_text) between 1 and 65536 and math_hash(payload_text)=claimed_digest,'valuation bytes changed');
    v:=payload_text::jsonb;
    if v->>'purposeId' is distinct from 'e01:marginal-shortening-shadow' then return record_valuation_before_marginal(payload_text,claimed_digest,previous_movement); end if;
    perform pg_advisory_xact_lock(270292,hashtext((v->>'workId')||chr(31)||'e01:marginal-shortening-shadow'));perform require_mathematical_custody();
    select * into strict e from marginal_entries where valuation_digest=claimed_digest;
    perform expansion_assert(previous_movement is null and v=e.entry->'valuation' and expansion_canonical(v)=payload_text
        and exists(select from marginal_cuts c join expansion_state s on c.expansion_cut=s.active_cut where c.digest=e.cut_digest),'unbound marginal valuation');
    select * into old from valuations where digest=claimed_digest;
    if found then perform expansion_assert(old.payload=payload_text and old.previous_movement_digest is null,'marginal replay changed');
        return jsonb_build_object('status','exact_replay','valuationDigest',claimed_digest,'earned',false);end if;
    insert into valuations values(claimed_digest,payload_text,e.work_id,'e01:marginal-shortening-shadow',v,null);
    return jsonb_build_object('status','valuation_recorded','valuationDigest',claimed_digest,'earned',false);
end $$;
alter function lts_automated_points.require_semantic_binding(text,text) rename to require_binding_before_marginal;
create function lts_automated_points.require_semantic_binding(result_digest text,accounting_fact text) returns void
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
begin
    if not exists(select from valuations where digest=result_digest and purpose_id='e01:marginal-shortening-shadow') then
        perform require_binding_before_marginal(result_digest,accounting_fact);return;end if;
    perform require_mathematical_custody();
    perform expansion_assert(exists(select from marginal_entries e join marginal_cuts c on c.digest=e.cut_digest join expansion_state s on s.active_cut=c.expansion_cut
        join valuations v on v.digest=e.valuation_digest where e.valuation_digest=result_digest and e.accounting_digest=accounting_fact and v.facts=e.entry->'valuation'),
        'exact marginal accounting binding required');
end $$;
drop trigger zz_recognition_semantic_movement on lts_automated_points.movements;
create trigger zz_recognition_semantic_movement before insert on lts_automated_points.movements
    for each row when (new.purpose_id not in ('mathematical:verified-impact','expanded-recognition-shadow','e01:marginal-shortening-shadow'))
    execute function lts_automated_points.check_semantic_movement();
revoke all on function lts_automated_points.marginal_cumulative(jsonb,numeric,numeric),lts_automated_points.activate_marginal_cut(text,text),
    lts_automated_points.record_valuation(text,text,text),lts_automated_points.require_semantic_binding(text,text) from public;
grant execute on function lts_automated_points.activate_marginal_cut(text,text) to lts_recognition_shadow_custodian;
grant execute on function lts_automated_points.record_valuation(text,text,text) to lts_automated_points_scorer;

-- External independent verifier MUST verify the signed complete cross-channel
-- census and selection, exact evidence, and cross-family equivalence, then
-- supply these exact bytes. SQL authenticates the existing custodian role,
-- not Ed25519 signatures. No operator can choose a different award amount.
create function lts_automated_points.activate_unified_cut(input_wire text,expected_digest text) returns boolean
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare doc jsonb; item jsonb; s jsonb; v valuations; ep expansion_cut_entries;
    p jsonb; out_body jsonb; source_body jsonb; units jsonb; unit text; e02 semantic_bindings;
    math mathematical_cut_entries; general general_mathematical_achievements; dec jsonb; comparison jsonb;
    active_expansion text; act text; n integer; marginal marginal_entries;
begin
    perform require_shadow();
    perform 1 from lts_recognition_shadow_control.scope where singleton for share;
    perform pg_advisory_xact_lock(270311,0);
    perform require_mathematical_custody();
    perform expansion_assert(input_wire is not null and octet_length(input_wire) between 1 and 2097152
        and math_hash(input_wire)=expected_digest,'unified cut bytes changed');
    doc:=input_wire::jsonb;
    perform expansion_assert(expansion_canonical(doc)=input_wire and doc->>'schema'='lts.recognition.unified-cut.v1'
        and doc->>'mode'='synthetic-shadow-only' and doc->'earned'='false'::jsonb
        and (select count(*) from jsonb_object_keys(doc))=7 and expansion_digest(doc->>'censusDigest')
        and jsonb_typeof(doc->'entries')='array' and jsonb_array_length(doc->'entries') between 1 and 128,
        'invalid unified cut wire');
    select active_cut into strict active_expansion from expansion_state where singleton and fenced;
    perform expansion_assert(active_expansion=doc->>'expansionCutDigest','unified cut does not bind active expansion cut');
    perform expansion_assert(doc->'marginalCutDigest'=coalesce((select to_jsonb(digest) from marginal_cuts where expansion_cut=active_expansion),'null'::jsonb), 'unified cut omitted or changed marginal custody');
    perform expansion_assert(not exists(select from marginal_cuts c where c.expansion_cut<>active_expansion)
        and not (exists(select from marginal_cuts) and exists(select from expansion_cut_entries e where e.cut_digest=active_expansion and e.entry->>'category'='E01')),
        'unified marginal cut conflicts with active ordinary E01');
    select active_cut into strict act from unified_state where singleton;
    if act=expected_digest then return false; end if;
    perform expansion_assert(not exists(select from unified_cuts) and not exists(select from movements)
        and not exists(select from authorizations) and not exists(select from contribution_points_v1.events)
        and not exists(select from expansion_prior),'unified cut rotation, prior obligations or correction not qualified');
    perform expansion_assert((select count(*) from valuations)=jsonb_array_length(doc->'entries'),
        'unified cut omitted staged valuation');
    insert into unified_cuts values(expected_digest,input_wire,active_expansion);
    for item in select value from jsonb_array_elements(doc->'entries') loop
        perform expansion_assert((select count(*) from jsonb_object_keys(item))=10 and item ?& array['workId','purposeId','valuationDigest',
            'accountingDigest','policyDigest','effectDigest','units','sourceDigest','priorityCutDigest','selection']
            and valid_id(item->>'workId') and item->>'purposeId' in ('expanded-recognition-shadow','mathematical:verified-impact','e02:checking-efficiency','e01:marginal-shortening-shadow')
            and not exists(select from unnest(array['valuationDigest','accountingDigest','policyDigest','effectDigest','sourceDigest','priorityCutDigest']) k
                where not expansion_digest(item->>k)) and expansion_units(item->'units') and jsonb_array_length(item->'units')>0,
            'invalid unified effect mapping');
        s:=item->'selection';
        perform expansion_assert((select count(*) from jsonb_object_keys(s))=10 and s ?& array['actorId','artifactDigest','claimDigest','targetId',
            'admittedFrom','admittedThrough','policyDigest','admissionDigests','verificationDigests','verificationTimes']
            and s->>'actorId' ~ '^github:[1-9][0-9]{0,19}$' and substring(s->>'actorId' from 8)::numeric <= 18446744073709551615
            and expansion_digest(s->>'artifactDigest') and expansion_digest(s->>'claimDigest')
            and s->>'targetId' ~ '^[A-Za-z0-9_][A-Za-z0-9_.:''-]{0,159}$' and s->>'policyDigest'=item->>'policyDigest'
            and expansion_int(s->'admittedFrom',1,9007199254740991)=expansion_int(s->'admittedThrough',1,9007199254740991)
            and expansion_units(s->'admissionDigests',256) and jsonb_array_length(s->'admissionDigests')>0
            and expansion_units(s->'verificationDigests',256) and jsonb_array_length(s->'verificationDigests')>0
            and jsonb_typeof(s->'verificationTimes')='array' and jsonb_array_length(s->'verificationTimes') between 1 and 256
            and not exists(select from jsonb_array_elements(s->'verificationTimes') t where expansion_int(t,1,9007199254740991)<(s->>'admittedThrough')::numeric),
            'unified exact admission required');
        select * into strict v from valuations where digest=item->>'valuationDigest';
        perform expansion_assert(math_hash(v.payload)=v.digest and v.facts=v.payload::jsonb and v.previous_movement_digest is null
            and (v.work_id,v.purpose_id,v.facts->>'policyDigest')=(item->>'workId',item->>'purposeId',item->>'policyDigest'),
            'unified valuation binding changed');
        perform require_semantic_binding(v.digest,item->>'accountingDigest');
        perform expansion_assert(v.purpose_id='e01:marginal-shortening-shadow' or not exists(
            select from marginal_cuts c cross join lateral jsonb_array_elements(c.wire::jsonb->'rows') r
            where r->>'effectDigest'=item->>'effectDigest'), 'unified marginal achievement cannot be reclassified');
        -- Reuse the pre-existing independent score and semantic binding. The
        -- cross-family map cannot substitute an expansion or mathematical unit.
        if v.purpose_id='expanded-recognition-shadow' then
            select e.* into strict ep from expansion_cut_entries as e
                where e.cut_digest=active_expansion and e.valuation_digest=v.digest;
            -- Read the stored expansion cut, never the input_wire parameter of this function.
            select packet.value->'packet' into strict p
                from expansion_cuts as stored_cut
                cross join lateral jsonb_array_elements(stored_cut.input_wire::jsonb->'packets') as packet(value)
                where stored_cut.digest=active_expansion and packet.value->>'receiptDigest'=ep.entry->>'receiptDigest';
            out_body:=p->'outcome'->'body';
            perform expansion_assert(ep.achievement_digest=item->>'effectDigest' and v.facts->'newUnits'=item->'units'
                and ep.accounting_digest=item->>'accountingDigest' and item->>'sourceDigest'=expansion_fact_digest(p->'outcome','expansion-outcome')
                and s->>'targetId'=ep.entry->>'targetId' and s->>'artifactDigest'=out_body->>'candidateArtifactDigest'
                and s->>'claimDigest'=out_body->>'claimDigest' and (out_body->'observedActors') ? (s->>'actorId')
                and (s->'verificationDigests') ? (out_body->>'verificationDigest')
                and s->'admittedFrom'=out_body->'eventOrdinal' and s->'admittedFrom'=p->'clock'->'body'->'eventOrdinal',
                'unified expansion admission or effect changed');
        elsif v.purpose_id='mathematical:verified-impact' then
            select e.* into strict math from mathematical_bindings b join mathematical_cut_entries e using(cut_digest,decision_digest)
                where b.valuation_digest=v.digest and b.accounting_digest=item->>'accountingDigest';
            select * into strict general from general_mathematical_achievements g where (g.cut_digest,g.decision_digest)=(math.cut_digest,math.decision_digest);
            dec:=(math.entry->>'decision')::jsonb; comparison:=general.comparison_wire::jsonb;
            select coalesce(jsonb_agg(u order by u collate "C"),'[]'::jsonb) into units from
                (select distinct value u from jsonb_array_elements_text(comparison->5) where not ((comparison->4) ? value)) x;
            perform expansion_assert(item->>'effectDigest'=general.achievement_digest and item->'units'=units
                and item->>'sourceDigest'=math.decision_digest and s->>'targetId'=dec->>'targetId'
                and s->'admittedFrom'=dec->'ordinal' and dec->>'policyDigest'=s->>'policyDigest'
                and math_hash(general.comparison_wire)=dec->>'comparisonDigest', 'unified mathematical frontier or admission changed');
        elsif v.purpose_id='e01:marginal-shortening-shadow' then
            select * into strict marginal from marginal_entries where valuation_digest=v.digest and cut_digest=doc->>'marginalCutDigest';
            perform expansion_assert(item->>'sourceDigest'=marginal.entry->>'sourceDigest' and item->>'effectDigest'=marginal.entry->>'effectDigest'
                and item->'units'=v.facts->'newUnits' and s=marginal.entry->'selection' and item->>'accountingDigest'=marginal.accounting_digest,
                'unified marginal admission or interval changed');
        else
            select * into strict e02 from semantic_bindings b where b.valuation_digest=v.digest and b.accounting_digest=item->>'accountingDigest';
            -- E02 fixture-specific normalized transition. The real adapter must
            -- establish common units/effect independently of purpose labels.
            perform expansion_assert(item->>'sourceDigest'=e02.source_digest and s->>'artifactDigest'=e02.comparison[2]
                and item->>'effectDigest'=expansion_hash(jsonb_build_array('fixture-e02-transition',e02.comparison[1],e02.comparison[2]))
                and item->'units'=jsonb_build_array(expansion_hash(jsonb_build_array('fixture-e02-capability',item->>'effectDigest'))),
                'unified E02 effect or admission changed');
        end if;
        insert into unified_entries values(expected_digest,v.digest,v.work_id,v.purpose_id,item->>'effectDigest',item->>'accountingDigest',item);
        for unit in select value from jsonb_array_elements_text(item->'units') loop
            insert into unified_cut_units values(expected_digest,unit,v.digest);
        end loop;
    end loop;
    perform expansion_assert(not exists(select from expansion_cut_entries e where e.cut_digest=active_expansion and not exists(
        select from unified_entries u where u.cut_digest=expected_digest and u.valuation_digest=e.valuation_digest)), 'unified cut omitted expansion candidate');
    perform expansion_assert(not exists(select from mathematical_cut_entries e
        where e.cut_digest=(select digest from mathematical_cuts order by generation desc limit 1) and not exists(
            select from unified_entries u join mathematical_bindings b on (u.valuation_digest,u.accounting_digest)=(b.valuation_digest,b.accounting_digest)
            where u.cut_digest=expected_digest and (b.cut_digest,b.decision_digest)=(e.cut_digest,e.decision_digest))), 'unified cut omitted mathematical candidate');
    perform expansion_assert(not exists(select from semantic_frontier_edges f where f.frontier_digest=(select digest from semantic_frontiers order by generation desc limit 1)
        and not exists(select from unified_entries u join semantic_bindings b on (u.valuation_digest,u.accounting_digest)=(b.valuation_digest,b.accounting_digest)
            where u.cut_digest=expected_digest and (b.frontier_digest,b.transition_digest,b.scope_digest)=(f.frontier_digest,f.transition_digest,f.scope_digest))), 'unified cut omitted E02 candidate');
    perform expansion_assert(not exists(select from marginal_entries e where not exists(select from unified_entries u where u.cut_digest=expected_digest and u.valuation_digest=e.valuation_digest)), 'unified cut omitted marginal candidate');
    update unified_state set active_cut=expected_digest where singleton;
    return true;
end $$;

create function lts_automated_points.require_unified_entry(result_digest text,accounting_fact text) returns lts_automated_points.unified_entries
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare e unified_entries; active text;
begin
    perform require_mathematical_custody();
    select active_cut into strict active from unified_state where singleton;
    perform expansion_assert(active is not null and exists(select from unified_cuts c join expansion_state s
        on s.active_cut=c.expansion_cut where c.digest=active and s.fenced), 'unified active cut unavailable');
    select * into e from unified_entries where cut_digest=active and valuation_digest=result_digest and accounting_digest=accounting_fact;
    perform expansion_assert(e.valuation_digest is not null,'unified exact valuation and accounting receipt required');
    return e;
end $$;

-- No competing valuation can be staged after sealing. Follow existing pair ->
-- custody lock order. Activation holds exclusive custody and never waits on pair locks.
create function lts_automated_points.check_unified_valuation() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
begin
    perform require_mathematical_custody();
    if exists(select from unified_cuts) then
        perform expansion_assert(exists(select from unified_entries e join unified_state s on e.cut_digest=s.active_cut
            where e.valuation_digest=new.digest), 'unified cut sealed; valuation not admitted');
    end if;
    return new;
end $$;
create trigger zz_unified_valuation before insert on lts_automated_points.valuations for each row execute function lts_automated_points.check_unified_valuation();

create function lts_automated_points.pin_unified_authorization() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare e unified_entries;
begin
    e:=require_unified_entry(new.valuation_digest,new.evidence_digest);
    perform expansion_assert(new.previous_movement_digest is null and new.coverage='complete' and new.overlap='clear', 'unified originals require clear complete authorization');
    insert into unified_authorizations values(new.id,e.cut_digest,e.valuation_digest);
    return new;
end $$;
create trigger zz_unified_authorization after insert on lts_automated_points.authorizations for each row execute function lts_automated_points.pin_unified_authorization();

-- Replace ONLY the optional lab fence dispatch; frozen 046 file is unchanged.
-- Legacy 029 stays fenced. Every automated movement still runs its original
-- strict semantic/expiry/overlap triggers and the final unified trigger below.
create or replace function lts_automated_points.expansion_fence_incumbent() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare a authorizations;
begin
    perform require_mathematical_custody();
    if TG_TABLE_SCHEMA='lts_automated_points' and TG_TABLE_NAME='movements' then
        select * into strict a from authorizations where id=new.authorization_id;
        perform require_unified_entry(new.valuation_digest,a.evidence_digest);
        return new;
    end if;
    raise exception 'legacy 029 writer remains fenced in unified qualification';
end $$;
create function lts_automated_points.check_unified_movement() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare a authorizations; e unified_entries; v valuations; u text; actor text; history numeric; balance numeric; share numeric;
begin
    select * into strict a from authorizations where id=new.authorization_id;
    e:=require_unified_entry(new.valuation_digest,a.evidence_digest);
    -- Same final transaction lock as 046 (after native pair/custody locks).
    -- Serializes only shadow reservations, never checking/merging.
    perform pg_advisory_xact_lock(270320,2);
    select * into strict v from valuations where digest=new.valuation_digest;
    perform expansion_assert(new.previous_movement_digest is null and a.previous_movement_digest is null
        and (new.work_id,new.purpose_id)=(e.work_id,e.purpose_id) and a.coverage='complete' and a.overlap='clear'
        and exists(select from unified_authorizations b where (b.authorization_id,b.cut_digest,b.valuation_digest)=(a.id,e.cut_digest,e.valuation_digest))
        and not exists(select from lts_recognition_shadow_control.revoked_authorizations r where r.authorization_id=a.id)
        and a.expires_at>clock_timestamp(), 'unified movement requires exact live original authorization');
    perform expansion_assert((select count(*) from (select 1 from movements limit 4097) s)<4096,'unified local journal bound');
    for actor,share in select value->>'beneficiaryId',(value->>'minor')::numeric from jsonb_array_elements(v.facts->'allocations') loop
        select coalesce(sum(greatest(delta_minor,0)::numeric),0),coalesce(sum(delta_minor::numeric),0) into history,balance
            from movement_deltas where beneficiary_id=actor;
        perform expansion_assert(history+share<=9223372036854775807 and balance+share between 0 and 9223372036854775807,
            'unified aggregate integer range exceeded');
    end loop;
    insert into unified_origins values(e.achievement_digest,new.work_id,new.valuation_digest,new.digest);
    for u in select unit_digest from unified_cut_units where cut_digest=e.cut_digest and valuation_digest=e.valuation_digest loop
        insert into unified_origin_units values(u,e.achievement_digest);
    end loop;
    perform expansion_assert(a.expires_at>clock_timestamp(),'unified authorization expired before movement');
    return new;
end $$;
create trigger zzzzz_unified_movement before insert on lts_automated_points.movements
    for each row execute function lts_automated_points.check_unified_movement();

create function lts_automated_points.withdraw_unified_cut(expected_digest text) returns boolean
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
begin
    perform require_shadow();perform 1 from lts_recognition_shadow_control.scope where singleton for share;
    perform pg_advisory_xact_lock(270311,0);perform require_mathematical_custody();
    update unified_state set active_cut=null where singleton and active_cut=expected_digest;
    return found;
end $$;
-- Independent restore checkpoint includes all exact new custody tables.
alter function lts_automated_points.strict_journal_digest() rename to strict_journal_digest_without_unified;
create function lts_automated_points.strict_journal_digest() returns jsonb
language plpgsql stable security definer set search_path=pg_catalog,lts_automated_points set timezone='UTC' as $$
declare s jsonb:=strict_journal_digest_without_unified(); source regclass; n bigint; h text; pin jsonb:='{}'::jsonb;
begin
    foreach source in array array['unified_cuts','unified_state','unified_entries','unified_cut_units','unified_authorizations','unified_origins','unified_origin_units','marginal_cuts','marginal_entries']::regclass[] loop
        execute format($query$ select count(*),math_hash(coalesce(string_agg(h,'' order by h collate "C"),''))
            from (select math_hash(to_jsonb(row_data)::text) h from %s row_data limit 4097) bounded $query$,source) into n,h;
        if n>4096 then raise exception 'unified restore local table bound'; end if;
        pin:=pin||jsonb_build_object(source::text,jsonb_build_array(n,h));
    end loop;
    return s||jsonb_build_object('journalDigest',math_hash((s->>'journalDigest')||':'||pin::text));
end $$;
revoke all on function lts_automated_points.activate_unified_cut(text,text),lts_automated_points.require_unified_entry(text,text),
    lts_automated_points.check_unified_valuation(),lts_automated_points.pin_unified_authorization(),lts_automated_points.check_unified_movement(),
    lts_automated_points.withdraw_unified_cut(text),lts_automated_points.strict_journal_digest() from public;
grant execute on function lts_automated_points.activate_unified_cut(text,text),lts_automated_points.withdraw_unified_cut(text) to lts_recognition_shadow_custodian;
commit;
