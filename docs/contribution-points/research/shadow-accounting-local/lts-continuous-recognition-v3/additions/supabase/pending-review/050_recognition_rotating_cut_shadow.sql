-- OPTIONAL disposable shadow follow-up to 049. A bounded drained successor
-- protocol. Native/marginal old origins are carried, not newly admitted in
-- successors. No hosted/legacy writer qualification. Never install live.
begin;
select lts_automated_points.require_shadow();
lock table lts_automated_points.unified_cuts, lts_automated_points.movements,
    lts_automated_points.authorizations, lts_automated_points.valuations in access exclusive mode;
-- Install on an isolated fresh qualification database, before the first cut.
do $$ begin
    if exists(select from lts_automated_points.unified_cuts) or exists(select from lts_automated_points.valuations) then
        raise exception 'rotation migration requires a fresh disposable 049 journal';
    end if;
end $$;
create table lts_automated_points.unified_rotations (
    parent_cut text primary key references lts_automated_points.unified_cuts(digest),
    opening_count bigint not null check(opening_count>=0),
    opening_tail text,
    opening_digest text not null,
    expansion_successor text unique references lts_automated_points.expansion_cuts(digest),
    successor_cut text unique references lts_automated_points.unified_cuts(digest)
);
revoke all on lts_automated_points.unified_rotations from public;
create unique index unified_one_preparation on lts_automated_points.unified_rotations ((true)) where successor_cut is null;

create function lts_automated_points.begin_unified_rotation(expected_parent text) returns boolean
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare current_cut text; checkpoint jsonb; n bigint; tail text;
begin
    perform require_shadow();perform 1 from lts_recognition_shadow_control.scope where singleton for share;
    perform pg_advisory_xact_lock(270311,0);perform require_mathematical_custody();
    select active_cut into strict current_cut from unified_state where singleton;
    perform expansion_assert(expected_parent is not null and current_cut=expected_parent and not exists(select from unified_rotations where parent_cut=expected_parent or successor_cut is null),'rotation parent is not active or already retired');
    -- Never drop an unsettled positive entitlement. Finish it or explicitly
    -- withdraw the system for manual investigation; no implicit cancellation.
    perform expansion_assert(not exists(select from unified_entries e where e.cut_digest=current_cut and not exists(select from movements m where m.valuation_digest=e.valuation_digest))
        and not exists(select from valuations v where not exists(select from movements m where m.valuation_digest=v.digest)), 'rotation requires all selected valuations drained');
    perform expansion_assert(not exists(select from lts_recognition_projection.outbox o where o.projected_at is null)
        and not exists(select from contribution_points_v1.events),'rotation requires complete projected shadow census and no legacy events');
    select count(*) into n from movements;
    select digest into tail from movements order by sequence desc limit 1;
    checkpoint:=strict_journal_digest();
    insert into unified_rotations(parent_cut,opening_count,opening_tail,opening_digest) values(expected_parent,n,tail,checkpoint->>'journalDigest');
    -- All existing authorization receipts remain immutable. With no active cut,
    -- no new movement can pass the shared final writer guard during preparation.
    update unified_state set active_cut=null where singleton;
    return true;
end $$;

-- Derive the entire incumbent mapping from original globally booked movements,
-- not from a new contributor- or operator-selected effect identifier.
create function lts_automated_points.rotation_incumbents() returns jsonb
language plpgsql stable security definer set search_path=pg_catalog,lts_automated_points as $$
declare source jsonb; result jsonb:='[]'::jsonb; orig unified_origins; normalized jsonb; units jsonb;
begin
    perform require_shadow();
    for source in select value from jsonb_array_elements(expansion_incumbents()) loop
        perform expansion_assert(source->>'sourceKind'='automated','rotation legacy mapping not qualified');
        select * into strict orig from unified_origins o where o.movement_digest=source->>'sourceId';
        select jsonb_agg(unit_digest order by unit_digest collate "C") into units from unified_origin_units where achievement_digest=orig.achievement_digest;
        perform expansion_assert(expansion_units(units) and jsonb_array_length(units)>0,'rotation missing incumbent units');
        normalized:=jsonb_build_object('workId',orig.work_id,'achievementDigest',orig.achievement_digest,'newUnits',units,
            'basisDigest',expansion_hash(jsonb_build_array('lts.unified.incumbent-basis.v1',orig.valuation_digest)));
        result:=result||jsonb_build_array(source||jsonb_build_object('prior',normalized));
    end loop;
    return result;
end $$;

alter function lts_automated_points.activate_expansion_cut(text,text,text,text) rename to activate_expansion_cut_before_rotation;
revoke execute on function lts_automated_points.activate_expansion_cut_before_rotation(text,text,text,text) from lts_recognition_shadow_custodian;
create function lts_automated_points.activate_expansion_cut(input_wire text,expected_digest text,coverage_wire text,expected_coverage text) returns bigint
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare r unified_rotations; coverage_doc jsonb; bundle_doc jsonb; wanted jsonb; incumbent_doc jsonb; g bigint;
begin
    perform require_shadow();perform 1 from lts_recognition_shadow_control.scope where singleton for share;
    perform pg_advisory_xact_lock(270311,0);perform require_mathematical_custody();
    if not exists(select from unified_cuts) then return activate_expansion_cut_before_rotation(input_wire,expected_digest,coverage_wire,expected_coverage);end if;
    select * into r from unified_rotations where successor_cut is null;
    perform expansion_assert(r.parent_cut is not null and (r.expansion_successor is null or r.expansion_successor=expected_digest)
        and (select active_cut from unified_state where singleton) is null, 'rotation preparation not open or successor already pinned');
    perform expansion_assert(octet_length(input_wire) between 1 and 16777216 and math_hash(input_wire)=expected_digest and octet_length(coverage_wire) between 1 and 1048576 and math_hash(coverage_wire)=expected_coverage,'rotation input bytes changed');
    coverage_doc:=coverage_wire::jsonb;bundle_doc:=input_wire::jsonb;
    incumbent_doc:=rotation_incumbents();
    perform expansion_assert(coverage_doc->'incumbents'=incumbent_doc,'rotation incumbent coverage differs from booked global origins');
    -- 046 independently verifies each ownership correction and exact latest
    -- predecessor. All other booked expansion work must remain in prior.
    select coalesce(jsonb_agg(prior order by (prior->>'workId') collate "C"),'[]'::jsonb) into wanted from (
        select value->'prior' prior from jsonb_array_elements(incumbent_doc)
        union all
        select expansion_prior_from_valuation(v.facts) from expansion_origins o
        cross join lateral (select m.valuation_digest from movements m where m.work_id=o.work_id and m.purpose_id='expanded-recognition-shadow' order by m.sequence desc limit 1) h
        join valuations v on v.digest=h.valuation_digest
        where not exists(select from jsonb_array_elements(coverage_doc->'corrections') c where c->>'workId'=o.work_id)
    ) x;
    perform expansion_assert((select coalesce(jsonb_agg(value order by (value->>'workId') collate "C"),'[]'::jsonb) from jsonb_array_elements(bundle_doc->'cut'->'body'->'prior'))=wanted,'rotation prior inventory differs from committed journal');
    g:=activate_expansion_cut_before_rotation(input_wire,expected_digest,coverage_wire,expected_coverage);
    update unified_rotations set expansion_successor=expected_digest where parent_cut=r.parent_cut;
    return g;
end $$;

create or replace function lts_automated_points.check_unified_valuation() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
begin
    perform require_mathematical_custody();
    if not exists(select from unified_cuts) then return new; end if;
    if exists(select from unified_entries e join unified_state s on e.cut_digest=s.active_cut where e.valuation_digest=new.digest) then return new; end if;
    perform expansion_assert(new.purpose_id='expanded-recognition-shadow' and exists(
        select from unified_rotations r join expansion_cut_entries e on e.cut_digest=r.expansion_successor
        join expansion_state s on s.active_cut=e.cut_digest
        where r.successor_cut is null and e.valuation_digest=new.digest and e.work_id=new.work_id
          and e.previous_movement_digest is not distinct from new.previous_movement_digest and new.facts=e.entry->'valuation')
        and (select active_cut from unified_state where singleton) is null,'rotation valuation not admitted');
    return new;
end $$;

alter function lts_automated_points.activate_unified_cut(text,text) rename to activate_unified_cut_first;
revoke execute on function lts_automated_points.activate_unified_cut_first(text,text) from lts_recognition_shadow_custodian;
create function lts_automated_points.activate_unified_cut(input_wire text,expected_digest text) returns boolean
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare doc jsonb; item jsonb; s jsonb; v valuations; ep expansion_cut_entries; p jsonb; out_body jsonb;
    unit text; active_expansion text; act text; pending_rotation_row unified_rotations; orig unified_origins; initial_entry jsonb;
    original_value jsonb; correction boolean; actual_count bigint; actual_tail text;
begin
    perform require_shadow();perform 1 from lts_recognition_shadow_control.scope where singleton for share;
    perform pg_advisory_xact_lock(270311,0);perform require_mathematical_custody();
    if not exists(select from unified_cuts) then return activate_unified_cut_first(input_wire,expected_digest);end if;
    perform expansion_assert(input_wire is not null and octet_length(input_wire) between 1 and 2097152 and math_hash(input_wire)=expected_digest,'rotation unified cut bytes changed');
    select active_cut into strict act from unified_state where singleton;
    if act=expected_digest then return false;end if;
    select * into pending_rotation_row from unified_rotations where successor_cut is null;
    perform expansion_assert(act is null and pending_rotation_row.parent_cut is not null and pending_rotation_row.expansion_successor is not null and not exists(select from unified_cuts where digest=expected_digest),'rotation successor unavailable or retired cut');
    select active_cut into strict active_expansion from expansion_state where singleton and fenced;
    select count(*) into actual_count from movements;select digest into actual_tail from movements order by sequence desc limit 1;
    perform expansion_assert(actual_count=pending_rotation_row.opening_count and actual_tail is not distinct from pending_rotation_row.opening_tail,'rotation opening journal changed during preparation');
    doc:=input_wire::jsonb;
    perform expansion_assert(expansion_canonical(doc)=input_wire and doc->>'schema'='lts.recognition.unified-cut.v1'
        and doc->>'mode'='synthetic-shadow-only' and doc->'earned'='false'::jsonb and (select count(*) from jsonb_object_keys(doc))=7
        and expansion_digest(doc->>'censusDigest') and jsonb_typeof(doc->'entries')='array' and jsonb_array_length(doc->'entries')<=128
        and doc->>'expansionCutDigest'=active_expansion and active_expansion=pending_rotation_row.expansion_successor and doc->'marginalCutDigest'='null'::jsonb,
        'invalid rotating unified cut wire');
    -- Exact current set of staged (not already booked) valuations.
    perform expansion_assert((select count(*) from valuations v0 where not exists(select from movements m where m.valuation_digest=v0.digest))=jsonb_array_length(doc->'entries')
        and (select count(*) from expansion_cut_entries e where e.cut_digest=active_expansion)=jsonb_array_length(doc->'entries'),'rotation omitted staged candidate');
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
        perform expansion_assert(math_hash(v.payload)=v.digest and v.facts=v.payload::jsonb 
            and (v.work_id,v.purpose_id,v.facts->>'policyDigest')=(item->>'workId',item->>'purposeId',item->>'policyDigest'),
            'unified valuation binding changed');
        perform require_semantic_binding(v.digest,item->>'accountingDigest');
        perform expansion_assert(v.purpose_id='e01:marginal-shortening-shadow' or not exists(
            select from marginal_cuts c cross join lateral jsonb_array_elements(c.wire::jsonb->'rows') AS marginal_row(value)
            where marginal_row.value->>'effectDigest'=item->>'effectDigest'), 'unified marginal achievement cannot be reclassified');
        -- Reuse the pre-existing independent score and semantic binding. The
        -- cross-family map cannot substitute an expansion or mathematical unit.
        perform expansion_assert(v.purpose_id='expanded-recognition-shadow','rotating successor only admits expansion valuations');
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

        perform expansion_assert(v.previous_movement_digest is not distinct from ep.previous_movement_digest and not exists(select from movements m where m.valuation_digest=v.digest),'rotation candidate already booked or lineage changed');
        correction:=ep.previous_movement_digest is not null;
        if correction then
            select * into strict orig from unified_origins o where o.work_id=v.work_id and o.achievement_digest=item->>'effectDigest';
            select u.entry into strict initial_entry from unified_entries u join unified_authorizations a on (u.cut_digest,u.valuation_digest)=(a.cut_digest,a.valuation_digest)
                join movements m on m.authorization_id=a.authorization_id where m.digest=orig.movement_digest;
            select facts into strict original_value from valuations where digest=orig.valuation_digest;
            perform expansion_assert((original_value - array['allocations','evidenceDigest']::text[])=(v.facts - array['allocations','evidenceDigest']::text[])
                and ((initial_entry->'selection') - array['admissionDigests','verificationDigests','verificationTimes']::text[])=(s - array['admissionDigests','verificationDigests','verificationTimes']::text[])
                and initial_entry->'units'=item->'units' and initial_entry->>'purposeId'=item->>'purposeId', 'rotation correction changed original priority or compensated value');
        else
            perform expansion_assert(not exists(select from unified_origins o where o.work_id=v.work_id or o.achievement_digest=item->>'effectDigest')
                and not exists(select from unified_origin_units u where (item->'units') ? u.unit_digest),'rotation prior global compensation overlap');
        end if;
        insert into unified_entries values(expected_digest,v.digest,v.work_id,v.purpose_id,item->>'effectDigest',item->>'accountingDigest',item);
        for unit in select value from jsonb_array_elements_text(item->'units') loop
            insert into unified_cut_units values(expected_digest,unit,v.digest);
        end loop;
    end loop;
    perform expansion_assert(not exists(select from expansion_cut_entries e where e.cut_digest=active_expansion and not exists(
        select from unified_entries u where u.cut_digest=expected_digest and u.valuation_digest=e.valuation_digest)),'rotation omitted expansion candidate');
    update unified_rotations set successor_cut=expected_digest where parent_cut=pending_rotation_row.parent_cut;
    update unified_state set active_cut=expected_digest where singleton;
    return true;
end $$;

create or replace function lts_automated_points.pin_unified_authorization() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare e unified_entries; predecessor text;
begin
    e:=require_unified_entry(new.valuation_digest,new.evidence_digest);
    if e.purpose_id='expanded-recognition-shadow' then
        select previous_movement_digest into strict predecessor from expansion_cut_entries x where x.cut_digest=(select active_cut from expansion_state where singleton) and x.valuation_digest=e.valuation_digest;
    end if;
    perform expansion_assert(new.previous_movement_digest is not distinct from predecessor and new.coverage='complete' and new.overlap='clear','unified authorization lineage or clearance differs');
    insert into unified_authorizations values(new.id,e.cut_digest,e.valuation_digest);
    return new;
end $$;
create or replace function lts_automated_points.check_unified_movement() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare a authorizations; e unified_entries; v valuations; u text; actor text; history numeric; balance numeric; share numeric; orig unified_origins; predecessor text;
begin
    select * into strict a from authorizations where id=new.authorization_id;
    e:=require_unified_entry(new.valuation_digest,a.evidence_digest);
    -- Same final transaction lock as 046 (after native pair/custody locks).
    -- Serializes only shadow reservations, never checking/merging.
    perform pg_advisory_xact_lock(270320,2);
    select * into strict v from valuations where digest=new.valuation_digest;
    if e.purpose_id='expanded-recognition-shadow' then
        select previous_movement_digest into strict predecessor from expansion_cut_entries x where x.cut_digest=(select active_cut from expansion_state where singleton) and x.valuation_digest=e.valuation_digest;
    end if;
    perform expansion_assert(new.previous_movement_digest is not distinct from predecessor and a.previous_movement_digest is not distinct from predecessor
        and (new.work_id,new.purpose_id)=(e.work_id,e.purpose_id) and a.coverage='complete' and a.overlap='clear'
        and exists(select from unified_authorizations b where (b.authorization_id,b.cut_digest,b.valuation_digest)=(a.id,e.cut_digest,e.valuation_digest))
        and not exists(select from lts_recognition_shadow_control.revoked_authorizations r where r.authorization_id=a.id)
        and a.expires_at>clock_timestamp(), 'unified movement requires exact live original authorization');
    perform expansion_assert((select count(*) from (select 1 from movements limit 4097) s)<4096,'unified local journal bound');
    if predecessor is not null then
        select * into strict orig from unified_origins o where o.work_id=e.work_id and o.achievement_digest=e.achievement_digest;
        perform expansion_assert((select jsonb_agg(unit_digest order by unit_digest collate "C") from unified_origin_units where achievement_digest=orig.achievement_digest)=e.entry->'units'
            and a.expires_at>clock_timestamp(),'rotation correction origin or expiry changed');
        -- 046's earlier expansion movement trigger independently checks the exact
        -- correction, old/new allocation deltas and aggregate integer bounds.
        return new;
    end if;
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

-- Checkpoint includes open preparations and retired/active links. Existing
-- quarantine/recovery procedures continue to call the effective digest.
alter function lts_automated_points.strict_journal_digest() rename to strict_journal_digest_without_rotation;
create function lts_automated_points.strict_journal_digest() returns jsonb
language plpgsql stable security definer set search_path=pg_catalog,lts_automated_points set timezone='UTC' as $$
declare s jsonb:=strict_journal_digest_without_rotation(); n bigint; h text;
begin
    select count(*),math_hash(coalesce(string_agg(x,'' order by x collate "C"),'')) into n,h from
      (select math_hash(to_jsonb(row_data)::text) x from unified_rotations row_data limit 4097) bounded;
    perform expansion_assert(n<=4096,'rotation checkpoint bound');
    if n=0 then return s;end if;
    return s||jsonb_build_object('journalDigest',math_hash((s->>'journalDigest')||':'||n::text||':'||h));
end $$;
revoke all on function lts_automated_points.begin_unified_rotation(text),lts_automated_points.rotation_incumbents(),
    lts_automated_points.activate_expansion_cut(text,text,text,text),lts_automated_points.activate_unified_cut(text,text),lts_automated_points.strict_journal_digest() from public;
grant execute on function lts_automated_points.begin_unified_rotation(text),lts_automated_points.rotation_incumbents(),
    lts_automated_points.activate_expansion_cut(text,text,text,text),lts_automated_points.activate_unified_cut(text,text) to lts_recognition_shadow_custodian;
commit;
