-- OPTIONAL local compatibility qualification. Install after 051, before any cut.
-- This is a bridge for prepared 029 shadow obligations, NOT the production
-- Solution Points writer. No new legacy award, discretionary valuation or live access.
begin;
select lts_automated_points.require_shadow();
lock table lts_automated_points.unified_cuts,lts_automated_points.valuations,
    contribution_points_v1.events,contribution_points_v1.pools in access exclusive mode;
do $$ begin
  if exists(select from lts_automated_points.unified_cuts) or exists(select from lts_automated_points.valuations)
    or exists(select from lts_automated_points.expansion_cuts) then
    raise exception 'protected legacy bridge requires fresh private cut state';
  end if;
end $$;
create role lts_recognition_protected_legacy_runner nologin;
create table lts_automated_points.legacy_bridge_cut (
  singleton boolean primary key check(singleton), digest text not null unique, wire text not null
);
create table lts_automated_points.legacy_bridge_entries (
  pool_id text primary key, work_id text not null, basis text not null,
  canonical_work text not null unique, achievement_digest text not null unique,
  source_digest text not null, prior jsonb not null, opening jsonb not null,
  release_command jsonb, unique(work_id,basis)
);
create table lts_automated_points.legacy_bridge_units (
  unit_digest text primary key, pool_id text not null references lts_automated_points.legacy_bridge_entries(pool_id)
);
create unique index legacy_bridge_unique_release on lts_automated_points.legacy_bridge_entries ((release_command->>'id')) where release_command is not null;
revoke all on lts_automated_points.legacy_bridge_cut,lts_automated_points.legacy_bridge_entries,lts_automated_points.legacy_bridge_units from public;

-- Complete exact original 029 row snapshot. Count limits are qualification
-- resource bounds, not contribution caps. Do not hide pending/unmapped events.
create function lts_automated_points.legacy_bridge_snapshot() returns jsonb
language plpgsql stable security definer set search_path=pg_catalog,lts_automated_points as $$
begin
  perform require_shadow();
  perform expansion_assert((select count(*) from (select 1 from contribution_points_v1.pools limit 65) q)<=64
    and (select count(*) from (select 1 from contribution_points_v1.events limit 4097) q)<=4096
    and not exists(select from contribution_points_v1.events e where not exists(
      select from contribution_points_v1.pools p where (p.work_id,p.basis)=(e.work_id,e.basis))),
    'legacy bridge incomplete prepared-pool census');
  return coalesce((select jsonb_agg(jsonb_build_object('pool',to_jsonb(p),
    'events',(select coalesce(jsonb_agg(to_jsonb(e) order by e.position),'[]'::jsonb) from contribution_points_v1.events e where (e.work_id,e.basis)=(p.work_id,p.basis)),
    'entitlements',(select coalesce(jsonb_agg(to_jsonb(t) order by t.beneficiary collate "C"),'[]'::jsonb) from contribution_points_v1.entitlements t where (t.work_id,t.basis)=(p.work_id,p.basis))) order by p.id collate "C")
    from contribution_points_v1.pools p),'[]'::jsonb);
end $$;

-- Recheck full original history and the *only* allowed suffix. The original
-- 029 writer performs its capture/decision/clearance/authorization checks.
-- Compare actual outbox coverage as well; projection timestamps may advance.
create function lts_automated_points.legacy_bridge_valid() returns boolean
language plpgsql stable security definer set search_path=pg_catalog,lts_automated_points as $$
declare current_doc jsonb; current_row jsonb; bridge_row legacy_bridge_entries;
  old_events jsonb; now_events jsonb; prefix_count integer; suffix_count integer; appended jsonb;
begin
  perform require_shadow();
  if not exists(select from legacy_bridge_cut) then
    return not exists(select from contribution_points_v1.events) and not exists(select from contribution_points_v1.pools);
  end if;
  current_doc:=legacy_bridge_snapshot();
  if jsonb_array_length(current_doc)<>(select count(*) from legacy_bridge_entries) then return false;end if;
  for current_row in select j.value from jsonb_array_elements(current_doc) j(value) loop
    select b.* into bridge_row from legacy_bridge_entries b where b.pool_id=current_row->'pool'->>'id';
    if not found or current_row->'pool'<>bridge_row.opening->'pool'
       or current_row->'entitlements'<>bridge_row.opening->'entitlements' then return false;end if;
    old_events:=bridge_row.opening->'events';now_events:=current_row->'events';
    prefix_count:=jsonb_array_length(old_events);suffix_count:=jsonb_array_length(now_events)-prefix_count;
    if suffix_count not between 0 and 1 or exists(select from jsonb_array_elements(old_events) with ordinality j(value,ord)
      where j.value is distinct from now_events->((j.ord-1)::integer)) then return false;end if;
    if suffix_count=1 then
      appended:=now_events->prefix_count;
      if bridge_row.release_command is null or appended->'command' is distinct from bridge_row.release_command
        or appended->>'id' is distinct from bridge_row.release_command->>'id'
        or appended->>'kind' is distinct from 'release' or (appended->>'position')::bigint <= (old_events->(prefix_count-1)->>'position')::bigint
        or appended->'acknowledgment'->>'status' is distinct from 'released_shadow'
        or appended->'acknowledgment'->'earned' is distinct from 'false'::jsonb then return false;end if;
    end if;
  end loop;
  return not exists(select from contribution_points_v1.events e where e.kind in ('prepare','hold','release','adjust') and not exists(
       select from contribution_points_v1.outbox o where (o.id,o.position,o.work_id,o.basis)=(e.id,e.position,e.work_id,e.basis)))
    and not exists(select from contribution_points_v1.outbox o where not exists(select from contribution_points_v1.events e
       where (o.id,o.position,o.work_id,o.basis)=(e.id,e.position,e.work_id,e.basis) and e.kind in ('prepare','hold','release','adjust')));
end $$;

-- Preserve source digests as of the handover, while independently checking
-- the exact allowable suffix on each subsequent census. No legacy points
-- appear in the new shadow movement table or its public totals.
alter function lts_automated_points.expansion_incumbents() rename to expansion_incumbents_before_legacy_bridge;
create function lts_automated_points.expansion_incumbents() returns jsonb
language plpgsql stable security definer set search_path=pg_catalog,lts_automated_points set timezone='UTC' as $$
declare originals jsonb;
begin
  originals:=expansion_incumbents_before_legacy_bridge();
  if not exists(select from legacy_bridge_cut) then return originals;end if;
  perform expansion_assert(legacy_bridge_valid(),'legacy bridge census or release history changed');
  return coalesce((select jsonb_agg(q.item order by (q.item->>'sourceKind') collate "C",(q.item->>'sourceId') collate "C") from (
    select j.value item from jsonb_array_elements(originals) j(value) where j.value->>'sourceKind'<>'legacy029'
    union all select jsonb_build_object('sourceKind','legacy029','sourceId',b.pool_id,'sourceDigest',b.source_digest) from legacy_bridge_entries b) q),'[]'::jsonb);
end $$;

-- Custody input contains exact original rows, independent normalized effect
-- coverage, and zero/one exact already-authorized release command per pool.
-- This is a synthetic sealed owner census, not proof of actual production data.
create function lts_automated_points.register_legacy_bridge(p_wire text,p_digest text) returns boolean
language plpgsql security definer set search_path=pg_catalog,lts_automated_points set timezone='UTC' as $$
declare doc jsonb; snapshot_doc jsonb; source_doc jsonb; item_doc jsonb; opening_doc jsonb; pool_doc jsonb; prior_doc jsonb;
  release_doc jsonb; first_event jsonb; state_event jsonb; decision_event jsonb; clearance_event jsonb; permit_event jsonb;
  source_key text; cutoff_at numeric; unit_key text;
begin
  perform require_shadow();perform 1 from lts_recognition_shadow_control.scope where singleton for share;
  perform pg_advisory_xact_lock(270311,0);perform require_mathematical_custody();
  perform expansion_assert(octet_length(p_wire) between 1 and 2097152 and math_hash(p_wire)=p_digest,'legacy bridge exact custody bytes required');
  if exists(select from legacy_bridge_cut b where b.digest=p_digest and b.wire=p_wire) then
    perform expansion_assert(legacy_bridge_valid(),'legacy bridge retry changed history');return false;
  end if;
  perform expansion_assert(not exists(select from legacy_bridge_cut) and not exists(select from unified_cuts)
    and not exists(select from expansion_cuts) and not exists(select from movements),'legacy bridge must precede first recognition cut');
  doc:=p_wire::jsonb;
  perform expansion_assert(expansion_canonical(doc)=p_wire and doc->>'schema'='lts.legacy.protected-shadow.v1'
    and doc->>'mode'='synthetic-shadow-only' and doc->'earned'='false'::jsonb
    and (select count(*) from jsonb_object_keys(doc))=6 and expansion_digest(doc->>'authorityDigest')
    and jsonb_typeof(doc->'entries')='array' and jsonb_array_length(doc->'entries') between 1 and 64,'legacy bridge invalid custody document');
  cutoff_at:=expansion_int(doc->'cutOrdinal',1,9007199254740991);
  snapshot_doc:=legacy_bridge_snapshot();source_doc:=expansion_incumbents_before_legacy_bridge();
  perform expansion_assert(jsonb_array_length(snapshot_doc)=jsonb_array_length(doc->'entries')
    and jsonb_array_length(source_doc)=jsonb_array_length(doc->'entries'),'legacy bridge incomplete pool inventory');
  insert into legacy_bridge_cut values(true,p_digest,p_wire);
  for item_doc in select j.value from jsonb_array_elements(doc->'entries') j(value) loop
    opening_doc:=item_doc->'opening';pool_doc:=opening_doc->'pool';prior_doc:=item_doc->'prior';release_doc:=item_doc->'release';
    perform expansion_assert((select count(*) from jsonb_object_keys(item_doc))=5 and item_doc ?& array['opening','prior','release','sourceDigest','admissionOrdinal']
      and snapshot_doc @> jsonb_build_array(opening_doc) and exists(select from jsonb_array_elements(snapshot_doc) j(value) where j.value=opening_doc)
      and expansion_int(item_doc->'admissionOrdinal',1,9007199254740991)<cutoff_at
      and source_doc @> jsonb_build_array(jsonb_build_object('sourceKind','legacy029','sourceId',pool_doc->>'id','sourceDigest',item_doc->>'sourceDigest'))
      and (select count(*) from jsonb_object_keys(prior_doc))=4 and prior_doc ?& array['workId','achievementDigest','newUnits','basisDigest']
      and prior_doc->>'workId' ~ '^[a-z][a-z0-9_-]{0,31}:[a-f0-9]{64}$' and expansion_digest(prior_doc->>'achievementDigest')
      and expansion_units(prior_doc->'newUnits') and jsonb_array_length(prior_doc->'newUnits')>0
      and prior_doc->>'basisDigest'=expansion_hash(jsonb_build_array('lts.legacy.protected-basis.v1',opening_doc,prior_doc->>'workId',prior_doc->>'achievementDigest',prior_doc->'newUnits',item_doc->'admissionOrdinal')),
      'legacy bridge opening or normalized basis differs');
    -- Initial qualification deliberately permits only unchanged positive pools;
    -- already adjusted, disputed, or unprepared obligations require new authority.
    perform expansion_assert(not exists(select from jsonb_array_elements(opening_doc->'events') j(value) where j.value->>'kind'='adjust')
      and (select count(*) from jsonb_array_elements(opening_doc->'events') j(value) where j.value->>'kind'='prepare')=1,'legacy bridge original pool not supported');
    select j.value into strict first_event from jsonb_array_elements(opening_doc->'events') j(value) where j.value->>'kind'='prepare';
    perform expansion_assert(first_event->>'id'=pool_doc->>'id' and first_event->'acknowledgment'->>'status'='prepared_shadow'
      and first_event->'command'->'amount'=pool_doc->'original_amount'
      and first_event->'command'->'allocations'=(select jsonb_object_agg(j.value->>'beneficiary',j.value->'original_amount') from jsonb_array_elements(opening_doc->'entitlements') j(value)), 'legacy bridge original amount or allocations differ');
    select j.value into strict state_event from jsonb_array_elements(opening_doc->'events') with ordinality j(value,ord)
      where j.value->>'kind' in ('prepare','hold','release') order by j.ord desc limit 1;
    if release_doc is distinct from 'null'::jsonb then
      select j.value into strict decision_event from jsonb_array_elements(opening_doc->'events') with ordinality j(value,ord) where j.value->>'kind'='decision' order by j.ord desc limit 1;
      select j.value into strict clearance_event from jsonb_array_elements(opening_doc->'events') with ordinality j(value,ord) where j.value->>'kind'='clearance' order by j.ord desc limit 1;
      select j.value into strict permit_event from jsonb_array_elements(opening_doc->'events') with ordinality j(value,ord) where j.value->>'kind'='authorization' order by j.ord desc limit 1;
      perform expansion_assert(jsonb_typeof(release_doc)='object' and (select count(*) from jsonb_object_keys(release_doc))=13
        and release_doc ?& array['id','kind','work_id','basis','pool_id','predecessor','decision_id','policy_digest','clearance_id','authorization_id','execution_ref','authority_ref','reason']
        and release_doc->>'kind'='release' and state_event->>'kind'<>'release'
        and contribution_points_v1.scoped_id(release_doc->>'id') and not exists(select from contribution_points_v1.events e where e.id=release_doc->>'id')
        and (release_doc->>'work_id',release_doc->>'basis',release_doc->>'pool_id')=(pool_doc->>'work_id',pool_doc->>'basis',pool_doc->>'id')
        and release_doc->>'predecessor'=state_event->>'id' and release_doc->>'decision_id'=decision_event->>'id'
        and release_doc->>'policy_digest'=decision_event->'command'->>'policy_digest'
        and release_doc->>'clearance_id'=clearance_event->>'id' and release_doc->>'authorization_id'=permit_event->>'id'
        and release_doc->>'execution_ref'=permit_event->'command'->>'execution_ref'
        and decision_event->'acknowledgment'->>'status'='decision_recorded' and decision_event->'command'->>'disposition'='eligible'
        and decision_event->'command'->'amount'=first_event->'command'->'amount' and decision_event->'command'->'allocations'=first_event->'command'->'allocations'
        and decision_event->>'id'=first_event->'command'->>'decision_id'
        and clearance_event->'command'->>'decision_id'=decision_event->>'id' and clearance_event->'command'->'complete'='true'::jsonb and clearance_event->'command'->>'overlap'='clear'
        and permit_event->'command'->>'decision_id'=decision_event->>'id' and permit_event->'command'->'enabled'='true'::jsonb
        and (state_event->>'kind'<>'hold' or (clearance_event->>'position')::bigint>(state_event->>'position')::bigint),'legacy bridge release lacks original exact clearance');
    end if;
    insert into legacy_bridge_entries values(pool_doc->>'id',pool_doc->>'work_id',pool_doc->>'basis',prior_doc->>'workId',prior_doc->>'achievementDigest',item_doc->>'sourceDigest',prior_doc,opening_doc,nullif(release_doc,'null'::jsonb));
    for unit_key in select j.value from jsonb_array_elements_text(prior_doc->'newUnits') j(value) loop
      insert into legacy_bridge_units values(unit_key,pool_doc->>'id');
    end loop;
  end loop;
  perform expansion_assert(legacy_bridge_valid(),'legacy bridge registered incomplete inventory');return true;
end $$;

-- Only allow opening with the exact protected legacy prior set. The normal
-- no-legacy opening still requires the original empty prior condition.
create function lts_automated_points.legacy_bridge_opening_ready() returns boolean
language sql stable security definer set search_path=pg_catalog,lts_automated_points as $$
 select legacy_bridge_valid() and
   (select coalesce(jsonb_agg(e.prior order by e.work_id collate "C"),'[]'::jsonb) from expansion_prior e)=
   (select coalesce(jsonb_agg(b.prior order by b.canonical_work collate "C"),'[]'::jsonb) from legacy_bridge_entries b)
$$;

-- Every family, not just expansion, shares the protected identity exclusions.
create function lts_automated_points.legacy_bridge_check_reservation() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
begin
  perform require_mathematical_custody();
  if tg_table_name='unified_entries' then
    perform expansion_assert(not exists(select from legacy_bridge_entries b where b.canonical_work=new.work_id or b.work_id=new.work_id or b.achievement_digest=new.achievement_digest)
      and not exists(select from legacy_bridge_units u where (new.entry->'units') ? u.unit_digest),'protected legacy compensation overlaps unified effect');
  else
    perform expansion_assert(not exists(select from legacy_bridge_units u where u.unit_digest=new.unit_digest),'protected legacy compensation overlaps unified unit');
  end if;
  return new;
end $$;
create trigger legacy_bridge_reservation before insert on lts_automated_points.unified_entries for each row execute function lts_automated_points.legacy_bridge_check_reservation();
create trigger legacy_bridge_unit before insert on lts_automated_points.unified_cut_units for each row execute function lts_automated_points.legacy_bridge_check_reservation();

-- Replace only the old incumbent fence's legacy branch. Unmapped events or
-- pools remain forbidden; automated writer checks keep their prior behavior.
create or replace function lts_automated_points.expansion_fence_incumbent() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare bridge_row legacy_bridge_entries; original_authorization authorizations;
begin
  -- Preserve the qualified 049 automated dispatch; 051's current resolver
  -- supplies the exact cut binding for an older outstanding authorization.
  perform require_mathematical_custody();
  if tg_table_schema='lts_automated_points' and tg_table_name='movements' then
    select a.* into strict original_authorization from authorizations a where a.id=new.authorization_id;
    perform require_unified_entry(new.valuation_digest,original_authorization.evidence_digest);
    return new;
  end if;
  perform 1 from lts_recognition_shadow_control.scope where singleton for share;
  perform pg_advisory_xact_lock_shared(270311,0);
  if tg_table_schema='contribution_points_v1' and exists(select from legacy_bridge_cut) then
    perform require_mathematical_custody();
    perform expansion_assert(tg_table_name='events','protected legacy bridge forbids new pools');
    select b.* into bridge_row from legacy_bridge_entries b where (b.work_id,b.basis)=(new.work_id,new.basis);
    perform expansion_assert(bridge_row.pool_id is not null and bridge_row.release_command is not null
      and new.kind='release' and new.command=bridge_row.release_command and new.id=bridge_row.release_command->>'id'
      and new.acknowledgment->>'status'='released_shadow' and new.acknowledgment->'earned'='false'::jsonb
      and not exists(select from contribution_points_v1.events e where e.id=new.id)
      and (select paused from lts_recognition_shadow_control.scope where singleton) is false
      and exists(select from unified_state s join unified_cuts c on c.digest=s.active_cut join expansion_state x on x.active_cut=c.expansion_cut join overlap_priority_cuts p on p.unified_cut=c.digest where s.singleton and x.fenced)
      and legacy_bridge_valid(),'protected legacy exact release unavailable');
    perform pg_advisory_xact_lock(270320,2);
    return new;
  end if;
  -- This optional fresh-lab migration admits original 029 setup before
  -- the protected inventory is sealed. Once any new cut exists, fail closed.
  perform expansion_assert(tg_table_schema='contribution_points_v1'
    and not (select fenced from expansion_state where singleton)
    and not exists(select from unified_cuts) and not exists(select from expansion_cuts)
    and not exists(select from valuations),'legacy 029 writer remains fenced');
  return new;
end $$;

-- No direct legacy table or apply_shadow grant. Runner uses the exact frozen
-- command and the unchanged legacy state machine. Role has no ability to
-- create a new decision or award. Replay remains a legacy receipt, not CP.
create function lts_automated_points.apply_protected_legacy_release(p_command jsonb) returns jsonb
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare result_doc jsonb;
begin
  perform require_shadow();
  perform expansion_assert(exists(select from legacy_bridge_entries b where b.release_command=p_command),'protected legacy command not sealed');
  result_doc:=contribution_points_v1.apply_shadow(p_command);
  perform expansion_assert(result_doc->>'status'='released_shadow' and result_doc->'earned'='false'::jsonb,'protected legacy writer refused exact original release');
  return result_doc;
end $$;

-- These three exact inherited bodies have only the explicit compatibility gate changes.
create or replace function lts_automated_points.activate_unified_cut_first(input_wire text,expected_digest text) returns boolean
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
        and not exists(select from authorizations) and legacy_bridge_opening_ready(),'unified cut rotation, prior obligations or correction not qualified');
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
create or replace function lts_automated_points.rotation_incumbents() returns jsonb
language plpgsql stable security definer set search_path=pg_catalog,lts_automated_points as $$
declare source jsonb; result jsonb:='[]'::jsonb; orig unified_origins; normalized jsonb; units jsonb;
begin
    perform require_shadow();
    for source in select value from jsonb_array_elements(expansion_incumbents()) loop
        if source->>'sourceKind'='legacy029' then
            select x.prior into strict normalized from legacy_bridge_entries x where x.pool_id=source->>'sourceId' and x.source_digest=source->>'sourceDigest';
            result:=result||jsonb_build_array(source||jsonb_build_object('prior',normalized));
            continue;
        end if;
        perform expansion_assert(source->>'sourceKind'='automated','rotation incumbent mapping not qualified');
        select * into strict orig from unified_origins o where o.movement_digest=source->>'sourceId';
        select jsonb_agg(unit_digest order by unit_digest collate "C") into units from unified_origin_units where achievement_digest=orig.achievement_digest;
        perform expansion_assert(expansion_units(units) and jsonb_array_length(units)>0,'rotation missing incumbent units');
        normalized:=jsonb_build_object('workId',orig.work_id,'achievementDigest',orig.achievement_digest,'newUnits',units,
            'basisDigest',expansion_hash(jsonb_build_array('lts.unified.incumbent-basis.v1',orig.valuation_digest)));
        result:=result||jsonb_build_array(source||jsonb_build_object('prior',normalized));
    end loop;
    return result;
end $$;
create or replace function lts_automated_points.activate_overlap_successor(p_expected_parent text,p_exp_wire text,p_exp_digest text,p_coverage_wire text,p_coverage_digest text,
 p_cut_wire text,p_cut_digest text,p_priority_wire text,p_priority_digest text) returns boolean
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare active_parent text; parent_priority text; priority_doc jsonb; cut_doc jsonb; bundle_doc jsonb; coverage_doc jsonb; incumbents_doc jsonb;
 booked_doc jsonb; item_doc jsonb; selection_doc jsonb; source_packet jsonb; outcome_body jsonb; stage_wire text;
 selected_entry expansion_cut_entries; unit_id text; opening_count bigint; opening_tail text; opening_checkpoint jsonb;
begin
 perform require_shadow();perform 1 from lts_recognition_shadow_control.scope where singleton for share;
 perform pg_advisory_xact_lock(270311,0);perform require_mathematical_custody();
 select s.active_cut into strict active_parent from unified_state s where singleton;
 if active_parent=p_cut_digest and exists(select from overlap_links l join overlap_priority_cuts p on p.unified_cut=l.successor_cut where l.parent_cut=p_expected_parent and l.successor_cut=p_cut_digest and p.digest=p_priority_digest and p.wire=p_priority_wire)
    and math_hash(p_cut_wire)=p_cut_digest and math_hash(p_exp_wire)=p_exp_digest and math_hash(p_coverage_wire)=p_coverage_digest
    and exists(select from expansion_cuts c join unified_cuts u on u.expansion_cut=c.digest where u.digest=p_cut_digest and c.digest=p_exp_digest and c.coverage_digest=p_coverage_digest and c.input_wire=p_exp_wire)
    then return false;end if;
 perform expansion_assert(active_parent=p_expected_parent and exists(select from unified_cuts c join expansion_state s on s.active_cut=c.expansion_cut where c.digest=active_parent and s.fenced)
   and not exists(select from overlap_links l where l.parent_cut=p_expected_parent or l.successor_cut=p_cut_digest)
   and legacy_bridge_valid() and not exists(select from unified_rotations), 'overlap parent not active or retired');
 select p.digest into strict parent_priority from overlap_priority_cuts p where p.unified_cut=active_parent;
 priority_doc:=overlap_validate_priority(p_priority_wire,p_priority_digest,parent_priority);
 perform expansion_assert(octet_length(p_cut_wire) between 1 and 2097152 and math_hash(p_cut_wire)=p_cut_digest and octet_length(p_exp_wire) between 1 and 16777216
   and math_hash(p_exp_wire)=p_exp_digest and octet_length(p_coverage_wire) between 1 and 1048576 and math_hash(p_coverage_wire)=p_coverage_digest,'overlap successor bytes changed');
 cut_doc:=p_cut_wire::jsonb;bundle_doc:=p_exp_wire::jsonb;coverage_doc:=p_coverage_wire::jsonb;
 perform expansion_assert(expansion_canonical(cut_doc)=p_cut_wire and cut_doc->>'schema'='lts.recognition.unified-cut.v1'
   and cut_doc->>'mode'='synthetic-shadow-only' and cut_doc->'earned'='false'::jsonb and cut_doc->>'expansionCutDigest'=p_exp_digest
   and cut_doc->'marginalCutDigest'='null'::jsonb and jsonb_typeof(cut_doc->'entries')='array' and jsonb_array_length(cut_doc->'entries')<=128
   and coverage_doc->'corrections'='[]'::jsonb and not exists(select from jsonb_array_elements(cut_doc->'entries') e(value) where e.value->>'purposeId'<>'expanded-recognition-shadow'), 'overlap successor only admits original expansion candidates');
 perform overlap_validate_mapping(priority_doc,cut_doc,p_priority_digest);
 -- Prior coverage is the actually booked census, not outstanding work. The
 -- latter is protected separately by the permanent unified reservations.
 incumbents_doc:=rotation_incumbents();
 perform expansion_assert(coverage_doc->'incumbents'=incumbents_doc,'overlap incumbent coverage differs');
 select coalesce(jsonb_agg(q.prior order by (q.prior->>'workId') collate "C"),'[]'::jsonb) into booked_doc from (
  select j.value->'prior' prior from jsonb_array_elements(incumbents_doc) j(value)
  union all select expansion_prior_from_valuation(v.facts) from expansion_origins o
   cross join lateral (select m.valuation_digest from movements m where m.work_id=o.work_id and m.purpose_id='expanded-recognition-shadow' order by m.sequence desc limit 1) h
   join valuations v on v.digest=h.valuation_digest) q;
 perform expansion_assert((select coalesce(jsonb_agg(j.value order by (j.value->>'workId') collate "C"),'[]'::jsonb) from jsonb_array_elements(bundle_doc->'cut'->'body'->'prior') j(value))=booked_doc, 'overlap booked prior census changed');
 select count(*) into opening_count from movements;select m.digest into opening_tail from movements m order by m.sequence desc limit 1;
 opening_checkpoint:=strict_journal_digest();
 -- This changes expansion_state only inside the same transaction. On any
 -- validation failure all state and the previous active cut roll back.
 perform activate_expansion_cut_before_rotation(p_exp_wire,p_exp_digest,p_coverage_wire,p_coverage_digest);
 perform overlap_validate_expansion_clock(priority_doc,p_exp_digest);
 perform expansion_assert((select count(*) from expansion_cut_entries e where e.cut_digest=p_exp_digest)=jsonb_array_length(cut_doc->'entries'), 'overlap expansion candidate census differs');
 insert into overlap_promotions values(true,p_exp_digest);
 insert into unified_cuts values(p_cut_digest,p_cut_wire,p_exp_digest);
 for item_doc in select j.value from jsonb_array_elements(cut_doc->'entries') j(value) loop
  select e.* into strict selected_entry from expansion_cut_entries e where e.cut_digest=p_exp_digest and e.valuation_digest=item_doc->>'valuationDigest';
  select t.payload into strict stage_wire from overlap_staged t where t.expansion_cut=p_exp_digest and t.valuation_digest=selected_entry.valuation_digest;
  select j.value->'packet' into strict source_packet from jsonb_array_elements(bundle_doc->'packets') j(value) where j.value->>'receiptDigest'=selected_entry.entry->>'receiptDigest';
  outcome_body:=source_packet->'outcome'->'body';selection_doc:=item_doc->'selection';
  perform expansion_assert(selected_entry.previous_movement_digest is null and stage_wire=expansion_canonical(selected_entry.entry->'valuation') and math_hash(stage_wire)=selected_entry.valuation_digest
   and item_doc->>'workId'=selected_entry.work_id and item_doc->>'effectDigest'=selected_entry.achievement_digest and item_doc->>'accountingDigest'=selected_entry.accounting_digest
   and item_doc->'units'=selected_entry.entry->'valuation'->'newUnits' and item_doc->>'policyDigest'=selected_entry.entry->'valuation'->>'policyDigest'
   and item_doc->>'sourceDigest'=expansion_fact_digest(source_packet->'outcome','expansion-outcome')
   and selection_doc->>'targetId'=selected_entry.entry->>'targetId' and selection_doc->>'artifactDigest'=outcome_body->>'candidateArtifactDigest'
   and selection_doc->>'claimDigest'=outcome_body->>'claimDigest' and (outcome_body->'observedActors') ? (selection_doc->>'actorId')
   and (selection_doc->'verificationDigests') ? (outcome_body->>'verificationDigest') and selection_doc->'policyDigest'=selected_entry.entry->'valuation'->'policyDigest'
   and selection_doc->'admittedFrom'=outcome_body->'eventOrdinal' and selection_doc->'admittedThrough'=outcome_body->'eventOrdinal' and selection_doc->'admittedFrom'=source_packet->'clock'->'body'->'eventOrdinal', 'overlap staged valuation or selected exact admission changed');
  perform expansion_assert(not exists(select from unified_entries e where e.work_id=selected_entry.work_id or e.achievement_digest=selected_entry.achievement_digest or e.valuation_digest=selected_entry.valuation_digest)
    and not exists(select from unified_cut_units u where (item_doc->'units') ? u.unit_digest)
    and not exists(select from marginal_cuts c cross join lateral jsonb_array_elements(c.wire::jsonb->'rows') j(value) where j.value->>'effectDigest'=selected_entry.achievement_digest)
    and not (selected_entry.entry->>'category'='E01' and exists(select from marginal_cuts)), 'overlap reserved effect or unit already admitted');
  -- 046 independently computed the exact value and allocations above. The
  -- scorer staged these same bytes before the custodian transaction. No pair
  -- lock taken under exclusive custody (avoids inverted lock order).
  insert into valuations values(selected_entry.valuation_digest,stage_wire,selected_entry.work_id,'expanded-recognition-shadow',stage_wire::jsonb,null);
  insert into unified_entries values(p_cut_digest,selected_entry.valuation_digest,selected_entry.work_id,'expanded-recognition-shadow',selected_entry.achievement_digest,selected_entry.accounting_digest,item_doc);
  for unit_id in select j.value from jsonb_array_elements_text(item_doc->'units') j(value) loop
   insert into unified_cut_units values(p_cut_digest,unit_id,selected_entry.valuation_digest);
  end loop;
 end loop;
 perform expansion_assert(not exists(select from expansion_cut_entries e where e.cut_digest=p_exp_digest and not exists(select from unified_entries u where u.cut_digest=p_cut_digest and u.valuation_digest=e.valuation_digest)), 'overlap omitted verified expansion candidate');
 insert into overlap_priority_cuts values(p_priority_digest,p_cut_digest,parent_priority,p_priority_wire);
 insert into overlap_links values(p_expected_parent,p_cut_digest,opening_count,opening_tail,opening_checkpoint->>'journalDigest');
 delete from overlap_promotions where singleton;
 update unified_state set active_cut=p_cut_digest where singleton;
 return true;
end $$;

-- Bind the complete immutable legacy source and permitted suffix into the
-- existing external checkpoint. Exclude derived projection timestamps only.
alter function lts_automated_points.strict_journal_digest() rename to strict_journal_digest_without_legacy_bridge;
create function lts_automated_points.strict_journal_digest() returns jsonb
language plpgsql stable security definer set search_path=pg_catalog,lts_automated_points set timezone='UTC' as $$
declare checkpoint_doc jsonb:=strict_journal_digest_without_legacy_bridge(); source_table regclass; row_count bigint; table_hash text; pin_doc jsonb:='{}'::jsonb;
begin
 if not exists(select from legacy_bridge_cut) then return checkpoint_doc;end if;
 perform expansion_assert(legacy_bridge_valid(),'legacy bridge restore census changed');
 foreach source_table in array array['legacy_bridge_cut','legacy_bridge_entries','legacy_bridge_units','contribution_points_v1.events','contribution_points_v1.pools','contribution_points_v1.entitlements','contribution_points_v1.outbox','contribution_points_v1.identities']::regclass[] loop
  execute format($query$ select count(*),math_hash(coalesce(string_agg(h,'' order by h collate "C"),'')) from
    (select math_hash((to_jsonb(row_data)-'projected_at')::text) h from %s row_data limit 4097) bounded $query$,source_table) into row_count,table_hash;
  perform expansion_assert(row_count<=4096,'legacy bridge restore local bound');pin_doc:=pin_doc||jsonb_build_object(source_table::text,jsonb_build_array(row_count,table_hash));
 end loop;
 return checkpoint_doc||jsonb_build_object('journalDigest',math_hash((checkpoint_doc->>'journalDigest')||':'||pin_doc::text));
end $$;
revoke all on function lts_automated_points.legacy_bridge_snapshot(),lts_automated_points.legacy_bridge_valid(),
 lts_automated_points.expansion_incumbents(),lts_automated_points.expansion_incumbents_before_legacy_bridge(),
 lts_automated_points.register_legacy_bridge(text,text),lts_automated_points.legacy_bridge_opening_ready(),
 lts_automated_points.legacy_bridge_check_reservation(),lts_automated_points.apply_protected_legacy_release(jsonb),
 lts_automated_points.strict_journal_digest() from public;
grant usage on schema lts_automated_points to lts_recognition_protected_legacy_runner;
grant execute on function lts_automated_points.apply_protected_legacy_release(jsonb) to lts_recognition_protected_legacy_runner;
revoke execute on function lts_automated_points.expansion_incumbents_before_legacy_bridge() from lts_recognition_shadow_custodian;
grant execute on function lts_automated_points.register_legacy_bridge(text,text),lts_automated_points.expansion_incumbents() to lts_recognition_shadow_custodian;
commit;
