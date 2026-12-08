-- Optional private rehearsal only. Install after 053. No new balance ledger.
-- The external custodian verifies exact Ed25519 evidence, signer independence
-- and invalidity before admitting these bytes. SQL independently derives the
-- value, compares the live predecessor and enforces the original reservation.
begin;
select lts_automated_points.require_shadow();
create table lts_automated_points.expansion_revisions (
  digest text primary key, wire text not null,
  valuation_digest text not null unique, payload text not null, accounting_digest text not null unique,
  work_id text not null, original_movement text not null references lts_automated_points.movements(digest),
  previous_movement text not null unique references lts_automated_points.movements(digest)
);
create table lts_automated_points.expansion_revision_authorizations (
  authorization_id text primary key references lts_automated_points.authorizations(id),
  revision_digest text not null references lts_automated_points.expansion_revisions(digest)
);
revoke all on lts_automated_points.expansion_revisions,lts_automated_points.expansion_revision_authorizations from public;

create function lts_automated_points.require_revision_custody() returns void
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
begin
  perform require_mathematical_custody();
  perform expansion_assert(exists(select from unified_state s join unified_cuts c on c.digest=s.active_cut
    join expansion_state x on x.active_cut=c.expansion_cut join overlap_priority_cuts p on p.unified_cut=c.digest
    cross join lts_recognition_shadow_control.scope control where s.singleton and x.fenced and control.singleton and not control.paused)
    and legacy_bridge_valid(),'revision requires active overlapping custody');
end $$;

create function lts_automated_points.register_expansion_revision(p_wire text,p_digest text) returns boolean
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare doc jsonb; head_doc jsonb; decision_doc jsonb; invalidity_doc jsonb; original_row movements;
  previous_row movements; old_value valuations; prior_value valuations; origin_row unified_origins;
  original_entry expansion_cut_entries; original_bundle jsonb; original_packet jsonb; original_cut jsonb;
  original_outcome jsonb; policy_row expansion_policies; replacement_doc jsonb; replacement_cut jsonb;
  new_outcome jsonb; computed jsonb; expected_value jsonb; retained_units jsonb:='[]'::jsonb;
  proposed_amount bigint:=0; proposed_allocations jsonb:='[]'::jsonb; proposed_band text:='reversed';
  work_key text; original_packet_digest text; head_digest text; decision_digest text;
  invalidity_digest text; replacement_digest text; replacement_value_digest text;
  value_wire text; value_digest text; accounting_digest_key text;
begin
  perform require_shadow();
  perform expansion_assert(octet_length(p_wire) between 1 and 2097152 and math_hash(p_wire)=p_digest,'revision custody bytes changed');
  doc:=p_wire::jsonb;
  perform expansion_assert(expansion_canonical(doc)=p_wire and doc->>'schema'='lts.expansion.revision.v1'
    and doc->>'mode'='synthetic-shadow-only' and doc->'earned'='false'::jsonb
    and (select count(*) from jsonb_object_keys(doc))=10 and doc ?& array['schema','mode','head','decision','replacementPacket','replacementCut','invalidation','retainedUnits','valuation','earned'], 'invalid revision document');
  head_doc:=doc->'head'->'body';decision_doc:=doc->'decision'->'body';work_key:=head_doc->>'workId';
  perform expansion_assert(work_key ~ '^expanded:[a-f0-9]{64}$','revision work key invalid');
  perform pg_advisory_xact_lock(270292,hashtext(work_key||chr(31)||'expanded-recognition-shadow'));
  perform require_revision_custody();
  perform pg_advisory_xact_lock(270320,2);
  if exists(select from expansion_revisions r where r.digest=p_digest and r.wire=p_wire) then return false;end if;
  select m.* into strict original_row from movements m where m.digest=head_doc->>'originalMovementDigest' and m.work_id=work_key and m.purpose_id='expanded-recognition-shadow' and m.previous_movement_digest is null;
  select m.* into strict previous_row from movements m where m.work_id=work_key and m.purpose_id='expanded-recognition-shadow' order by m.sequence desc limit 1;
  select v.* into strict old_value from valuations v where v.digest=original_row.valuation_digest;
  select v.* into strict prior_value from valuations v where v.digest=previous_row.valuation_digest;
  select o.* into strict origin_row from unified_origins o where o.work_id=work_key and o.movement_digest=original_row.digest;
  select e.* into strict original_entry from expansion_cut_entries e join unified_cuts c on c.expansion_cut=e.cut_digest join unified_entries u on u.cut_digest=c.digest and u.valuation_digest=e.valuation_digest
    where e.valuation_digest=old_value.digest and e.work_id=work_key and e.previous_movement_digest is null;
  select c.input_wire::jsonb into strict original_bundle from expansion_cuts c where c.digest=original_entry.cut_digest;
  original_cut:=original_bundle->'cut';
  select item.value->'packet' into strict original_packet from jsonb_array_elements(original_bundle->'packets') item(value) where item.value->>'receiptDigest'=original_entry.entry->>'receiptDigest';
  original_outcome:=original_packet->'outcome'->'body';original_packet_digest:=expansion_hash(jsonb_build_array('lts.expansion.packet.v1',original_packet));
  select p.* into strict policy_row from expansion_policies p where p.digest=old_value.facts->>'policyDigest';
  perform expansion_assert(old_value.facts=original_entry.entry->'valuation' and math_hash(old_value.payload)=old_value.digest and math_hash(prior_value.payload)=prior_value.digest
    and (prior_value.facts-array['band','amountMinor','allocations','evidenceDigest'])=(old_value.facts-array['band','amountMinor','allocations','evidenceDigest'])
    and (prior_value.facts->>'amountMinor')::numeric>0
    and origin_row.achievement_digest=old_value.facts->>'achievementDigest'
    and exists(select from expansion_origins o where o.work_id=work_key and o.movement_digest=original_row.digest and o.achievement_digest=origin_row.achievement_digest)
    and (select jsonb_agg(u.unit_digest order by u.unit_digest collate "C") from unified_origin_units u where u.achievement_digest=origin_row.achievement_digest)=old_value.facts->'newUnits'
    and (select jsonb_agg(u.unit_digest order by u.unit_digest collate "C") from expansion_origin_units u where u.work_id=work_key)=old_value.facts->'newUnits', 'revision original reservation or positive head differs');
  head_digest:=expansion_fact_digest(doc->'head','revision-head');decision_digest:=expansion_fact_digest(doc->'decision','revision-decision');
  perform expansion_assert(head_doc=jsonb_build_object('mode','synthetic-shadow-only','workId',work_key,'originalMovementDigest',original_row.digest,
    'previousMovementDigest',previous_row.digest,'originalValuationDigest',old_value.digest,'previousValuationDigest',prior_value.digest,'sourceCutDigest',expansion_fact_digest(original_cut,'expansion-complete-cut'),'complete',true,'earned',false), 'revision requires exact current movement head');
  perform expansion_assert((select count(*) from (select 1 from expansion_revisions limit 4097) bounded)<4096,'revision custody technical bound');
  perform expansion_assert(not exists(select from expansion_revisions r where r.previous_movement=previous_row.digest),'revision predecessor already reserved');
  perform expansion_assert((select count(distinct value) from jsonb_array_elements_text(jsonb_build_array(original_bundle->'approval'->>'issuer',original_cut->>'issuer',original_packet->'frontier'->>'issuer',original_packet->'outcome'->>'issuer',original_packet->'clock'->>'issuer',original_packet->'comparison'->>'issuer',original_packet->'identity'->>'issuer',original_packet->'accounting'->>'issuer',doc->'head'->>'issuer',doc->'decision'->>'issuer')))=10,'revision role aliases');
  perform expansion_assert(decision_doc ?& array['headDigest','originalPacketDigest','originalArtifactDigest','claimDigest','eventOrdinal','disposition','replacementPacketDigest','invalidationDigest','reasonDigest']
    and (select count(*) from jsonb_object_keys(decision_doc))=9 and decision_doc->>'headDigest'=head_digest and decision_doc->>'originalPacketDigest'=original_packet_digest
    and decision_doc->>'originalArtifactDigest'=original_outcome->>'candidateArtifactDigest' and decision_doc->>'claimDigest'=original_outcome->>'claimDigest' and decision_doc->'eventOrdinal'=original_outcome->'eventOrdinal' and expansion_digest(decision_doc->>'reasonDigest'),'revision exact decision changed');
  if decision_doc->>'disposition'='correct-verified-value' then
    replacement_doc:=doc->'replacementPacket';replacement_cut:=doc->'replacementCut';new_outcome:=replacement_doc->'outcome'->'body';
    replacement_digest:=expansion_hash(jsonb_build_array('lts.expansion.packet.v1',replacement_doc));
    perform expansion_assert(jsonb_typeof(replacement_doc)='object' and jsonb_typeof(replacement_cut)='object' and doc->'invalidation'='null'::jsonb and decision_doc->'invalidationDigest'='null'::jsonb and decision_doc->>'replacementPacketDigest'=replacement_digest
      and expansion_digest(expansion_fact_digest(replacement_cut,'expansion-complete-cut'))
      and replacement_cut->'body'->'members'=jsonb_build_array(replacement_digest) and replacement_cut->'body'->'complete'='true'::jsonb
      and replacement_cut->'body'->'prior'='[]'::jsonb and replacement_cut->'body'->'unresolvedEffects'='[]'::jsonb and replacement_cut->'body'->'unresolvedAchievements'='[]'::jsonb
      and replacement_cut->'body'->>'policyDigest'=policy_row.digest and replacement_cut->'body'->>'registryDigest'=math_hash(policy_row.registry_wire),'revision replacement complete review required');
    perform expansion_assert((select count(distinct value) from jsonb_array_elements_text(jsonb_build_array(original_bundle->'approval'->>'issuer',replacement_cut->>'issuer',replacement_doc->'frontier'->>'issuer',replacement_doc->'outcome'->>'issuer',replacement_doc->'clock'->>'issuer',replacement_doc->'comparison'->>'issuer',replacement_doc->'identity'->>'issuer',replacement_doc->'accounting'->>'issuer',doc->'head'->>'issuer',doc->'decision'->>'issuer')))=10,'revision replacement role aliases');
    computed:=expansion_expected(policy_row.policy_wire::jsonb,policy_row.registry_wire::jsonb,original_bundle->'approval',replacement_cut,replacement_doc);
    expected_value:=computed->'valuation';replacement_value_digest:=computed->>'valuationDigest';
    perform expansion_assert((new_outcome-array['frontierDigest','verificationDigest'])=(original_outcome-array['frontierDigest','verificationDigest'])
      and (expected_value-array['newUnits','band','amountMinor','allocations','evidenceDigest'])=(old_value.facts-array['newUnits','band','amountMinor','allocations','evidenceDigest'])
      and (old_value.facts->'newUnits') @> (expected_value->'newUnits') and (expected_value->>'amountMinor')::numeric<=(old_value.facts->>'amountMinor')::numeric, 'revision outside original verified scope or policy');
    retained_units:=expected_value->'newUnits';proposed_amount:=(expected_value->>'amountMinor')::bigint;proposed_band:=expected_value->>'band';proposed_allocations:=expected_value->'allocations';
    perform expansion_assert((proposed_amount,proposed_allocations) is distinct from ((prior_value.facts->>'amountMinor')::bigint,prior_value.facts->'allocations'),'revision has no economic change');
  elsif decision_doc->>'disposition'='reverse-invalid-effect' then
    invalidity_doc:=doc->'invalidation'->'body';invalidity_digest:=expansion_fact_digest(doc->'invalidation','revision-invalidity');
    perform expansion_assert(doc->'replacementPacket'='null'::jsonb and doc->'replacementCut'='null'::jsonb and decision_doc->'replacementPacketDigest'='null'::jsonb and decision_doc->>'invalidationDigest'=invalidity_digest
      and expansion_digest(invalidity_doc->>'invalidityEvidenceDigest')
      and invalidity_doc=jsonb_build_object('originalPacketDigest',original_packet_digest,'artifactDigest',original_outcome->>'candidateArtifactDigest','claimDigest',original_outcome->>'claimDigest','achievementDigest',origin_row.achievement_digest,'invalidityEvidenceDigest',invalidity_doc->>'invalidityEvidenceDigest','conclusion','verified-original-effect-invalid')
      and doc->'invalidation'->>'issuer' not in (original_bundle->'approval'->>'issuer',original_cut->>'issuer',original_packet->'frontier'->>'issuer',original_packet->'outcome'->>'issuer',original_packet->'clock'->>'issuer',original_packet->'comparison'->>'issuer',original_packet->'identity'->>'issuer',original_packet->'accounting'->>'issuer',doc->'head'->>'issuer',doc->'decision'->>'issuer'),'revision exact invalidity required');
  else raise exception 'unknown revision disposition';end if;
  -- newUnits stays the original reservation, not the current impact count.
  -- The signed revision separately retains the verified surviving units.
  expected_value:=old_value.facts||jsonb_build_object('band',proposed_band,'amountMinor',proposed_amount,'allocations',proposed_allocations,
    'evidenceDigest',expansion_hash(jsonb_build_array('lts.expansion.revision-evidence.v1',head_digest,decision_digest,replacement_value_digest,invalidity_digest)));
  perform expansion_assert(doc->'retainedUnits'=retained_units and doc->'valuation'=expected_value,'revision differs from independently recomputed valuation');
  value_wire:=expansion_canonical(expected_value);value_digest:=math_hash(value_wire);
  accounting_digest_key:=expansion_hash(jsonb_build_array('lts.expansion.revision-accounting.v1',p_digest,value_digest));
  insert into expansion_revisions values(p_digest,p_wire,value_digest,value_wire,accounting_digest_key,work_key,original_row.digest,previous_row.digest);
  return true;
end $$;

-- All writes use the original scorer/authorizer/runner roles. A custody record
-- is not itself a valuation or a movement. No direct table grants are added.
create function lts_automated_points.require_expansion_revision(p_valuation text,p_accounting text,p_predecessor text) returns void
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
begin
  perform require_revision_custody();
  perform expansion_assert(exists(select from expansion_revisions r join valuations v on v.digest=r.valuation_digest
    where r.valuation_digest=p_valuation and r.accounting_digest=p_accounting and r.previous_movement=p_predecessor
      and v.payload=r.payload and v.facts=r.payload::jsonb and v.previous_movement_digest=r.previous_movement
      and v.work_id=r.work_id and v.purpose_id='expanded-recognition-shadow'), 'revision exact accounting binding required');
end $$;

alter function lts_automated_points.record_valuation(text,text,text) rename to record_valuation_before_revision;
revoke execute on function lts_automated_points.record_valuation_before_revision(text,text,text) from lts_automated_points_scorer;
create function lts_automated_points.record_valuation(payload_text text,claimed_digest text,previous_movement text default null) returns jsonb
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare revision_row expansion_revisions; saved_row valuations;
begin
  perform require_shadow();
  select r.* into revision_row from expansion_revisions r where r.valuation_digest=claimed_digest;
  if not found then return record_valuation_before_revision(payload_text,claimed_digest,previous_movement);end if;
  perform pg_advisory_xact_lock(270292,hashtext(revision_row.work_id||chr(31)||'expanded-recognition-shadow'));
  perform require_revision_custody();
  perform expansion_assert(payload_text=revision_row.payload and math_hash(payload_text)=claimed_digest and previous_movement=revision_row.previous_movement,'revision scorer bytes or predecessor changed');
  select v.* into saved_row from valuations v where v.digest=claimed_digest;
  if found then
    perform expansion_assert(saved_row.payload=payload_text and saved_row.previous_movement_digest=previous_movement,'revision replay changed');
    return jsonb_build_object('status','exact_replay','valuationDigest',claimed_digest,'earned',false);
  end if;
  perform expansion_assert((select m.digest from movements m where m.work_id=revision_row.work_id and m.purpose_id='expanded-recognition-shadow' order by m.sequence desc limit 1)=previous_movement,'revision scorer stale predecessor');
  insert into valuations values(claimed_digest,payload_text,revision_row.work_id,'expanded-recognition-shadow',payload_text::jsonb,previous_movement);
  return jsonb_build_object('status','valuation_recorded','valuationDigest',claimed_digest,'earned',false);
end $$;

create function lts_automated_points.check_revision_movement(p_result text,p_authorization text,p_previous text,p_work text,p_purpose text) returns void
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare revision_row expansion_revisions; permit_row authorizations; next_value jsonb; old_value jsonb; actor_key text;
  before_share numeric; after_share numeric; total_balance numeric; positive_history numeric;
begin
  select r.* into strict revision_row from expansion_revisions r where r.valuation_digest=p_result;
  select a.* into strict permit_row from authorizations a where a.id=p_authorization;
  perform require_expansion_revision(p_result,permit_row.evidence_digest,p_previous);
  perform pg_advisory_xact_lock(270320,2);
  perform expansion_assert(p_work=revision_row.work_id and p_purpose='expanded-recognition-shadow'
    and permit_row.valuation_digest=p_result and permit_row.previous_movement_digest=p_previous and permit_row.coverage='complete' and permit_row.overlap='clear'
    and exists(select from expansion_revision_authorizations a where a.authorization_id=p_authorization and a.revision_digest=revision_row.digest)
    and (select m.digest from movements m where m.work_id=p_work and m.purpose_id=p_purpose order by m.sequence desc limit 1)=p_previous
    and not exists(select from lts_recognition_shadow_control.revoked_authorizations a where a.authorization_id=p_authorization)
    and permit_row.expires_at>clock_timestamp(),'revision stale, revoked or incomplete authorization');
  select v.facts into strict next_value from valuations v where v.digest=p_result;
  select v.facts into strict old_value from movements m join valuations v on v.digest=m.valuation_digest where m.digest=p_previous;
  perform expansion_assert((select count(*) from (select 1 from movements limit 4097) s)<4096 and (select jsonb_agg(u.unit_digest order by u.unit_digest collate "C") from expansion_origin_units u where u.work_id=p_work)=next_value->'newUnits','revision reservation or technical journal bound changed');
  for actor_key in select distinct j.value->>'beneficiaryId' from jsonb_array_elements((next_value->'allocations')||(old_value->'allocations')) j(value) loop
    select coalesce(sum(d.delta_minor::numeric),0),coalesce(sum(greatest(d.delta_minor,0)::numeric),0) into total_balance,positive_history from movement_deltas d where d.beneficiary_id=actor_key;
    select coalesce(sum((j.value->>'minor')::numeric),0) into before_share from jsonb_array_elements(old_value->'allocations') j(value) where j.value->>'beneficiaryId'=actor_key;
    select coalesce(sum((j.value->>'minor')::numeric),0) into after_share from jsonb_array_elements(next_value->'allocations') j(value) where j.value->>'beneficiaryId'=actor_key;
    perform expansion_assert(total_balance-before_share+after_share between 0 and 9223372036854775807 and positive_history+greatest(after_share-before_share,0)<=9223372036854775807,'revision projected integer range exceeded');
  end loop;
  perform expansion_assert(permit_row.expires_at>clock_timestamp(),'revision authorization expired before movement');
end $$;
create or replace function lts_automated_points.check_unified_valuation() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
begin
 if exists(select from expansion_revisions r where r.valuation_digest=new.digest) then
  perform require_revision_custody();
  perform expansion_assert(exists(select from expansion_revisions r where r.valuation_digest=new.digest and r.payload=new.payload and r.payload::jsonb=new.facts and r.work_id=new.work_id and new.purpose_id='expanded-recognition-shadow' and r.previous_movement=new.previous_movement_digest),'revision valuation not sealed');return new;
 end if;
 perform require_mathematical_custody();
 if not exists(select from unified_cuts) then return new;end if;
 perform expansion_assert(new.purpose_id='expanded-recognition-shadow' and new.previous_movement_digest is null and exists(
  select from overlap_promotions p join expansion_cut_entries e on e.cut_digest=p.expansion_cut
   join overlap_staged t on (t.expansion_cut,t.valuation_digest)=(e.cut_digest,e.valuation_digest)
   where p.singleton and e.valuation_digest=new.digest and e.work_id=new.work_id and t.payload=new.payload
   and e.entry->'valuation'=new.facts),'overlap valuation not staged for atomic admission');return new;
end $$;

create or replace function lts_automated_points.require_semantic_binding(result_digest text,accounting_fact text) returns void
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare selected_purpose text;
begin
 if exists(select from expansion_revisions r where r.valuation_digest=result_digest) then
  perform require_expansion_revision(result_digest,accounting_fact,(select v.previous_movement_digest from valuations v where v.digest=result_digest));return;
 end if;
 select v.purpose_id into selected_purpose from valuations v where v.digest=result_digest;
 if selected_purpose not in ('expanded-recognition-shadow','e01:marginal-shortening-shadow') or selected_purpose is null then
   perform require_binding_without_expansion(result_digest,accounting_fact);return;end if;
 perform require_mathematical_custody();
 if selected_purpose='expanded-recognition-shadow' then
  perform expansion_assert(exists(select from expansion_cut_entries e join valuations v on v.digest=e.valuation_digest
   where e.valuation_digest=result_digest and e.accounting_digest=accounting_fact and v.facts=e.entry->'valuation' and v.previous_movement_digest is not distinct from e.previous_movement_digest
    and (e.cut_digest=(select active_cut from expansion_state where singleton) or exists(select from unified_entries u join unified_cuts c on c.digest=u.cut_digest where u.valuation_digest=e.valuation_digest and u.accounting_digest=e.accounting_digest and c.expansion_cut=e.cut_digest))), 'overlap exact expansion binding required');
 else
  perform expansion_assert(exists(select from marginal_entries e join marginal_cuts c on c.digest=e.cut_digest join valuations v on v.digest=e.valuation_digest
   where e.valuation_digest=result_digest and e.accounting_digest=accounting_fact and v.facts=e.entry->'valuation'
   and (c.expansion_cut=(select active_cut from expansion_state where singleton) or exists(select from unified_entries u join unified_cuts uc on uc.digest=u.cut_digest where u.valuation_digest=e.valuation_digest and u.accounting_digest=e.accounting_digest and uc.expansion_cut=c.expansion_cut))), 'overlap exact marginal binding required');
 end if;
end $$;

create or replace function lts_automated_points.pin_expansion_authorization() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare expansion_row expansion_cut_entries; reservation_row unified_entries;
begin
 if exists(select from expansion_revisions r where r.valuation_digest=new.valuation_digest) then
  perform require_expansion_revision(new.valuation_digest,new.evidence_digest,new.previous_movement_digest);return new;
 end if;
 if exists(select from valuations v where v.digest=new.valuation_digest and v.purpose_id='expanded-recognition-shadow') then
  reservation_row:=require_unified_entry(new.valuation_digest,new.evidence_digest);
  perform require_semantic_binding(new.valuation_digest,new.evidence_digest);
  select e.* into strict expansion_row from expansion_cut_entries e join unified_cuts c on c.expansion_cut=e.cut_digest
   where c.digest=reservation_row.cut_digest and e.valuation_digest=new.valuation_digest and e.accounting_digest=new.evidence_digest;
  perform expansion_assert(new.previous_movement_digest is not distinct from expansion_row.previous_movement_digest,'overlap expansion authorization lineage changed');
  insert into expansion_authorization_cuts values(new.id,expansion_row.cut_digest,expansion_row.work_id);
 end if;return new;
end $$;

create or replace function lts_automated_points.pin_unified_authorization() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare e unified_entries; predecessor text;
begin
 if exists(select from expansion_revisions r where r.valuation_digest=new.valuation_digest) then
  perform require_expansion_revision(new.valuation_digest,new.evidence_digest,new.previous_movement_digest);
  perform expansion_assert(new.coverage='complete' and new.overlap='clear','revision incomplete authorization');
  insert into expansion_revision_authorizations select new.id,r.digest from expansion_revisions r where r.valuation_digest=new.valuation_digest;return new;
 end if;
    e:=require_unified_entry(new.valuation_digest,new.evidence_digest);
    if e.purpose_id='expanded-recognition-shadow' then
        select previous_movement_digest into strict predecessor from expansion_cut_entries x where x.cut_digest=(select c.expansion_cut from unified_cuts c where c.digest=e.cut_digest) and x.valuation_digest=e.valuation_digest;
    end if;
    perform expansion_assert(new.previous_movement_digest is not distinct from predecessor and new.coverage='complete' and new.overlap='clear','unified authorization lineage or clearance differs');
    insert into unified_authorizations values(new.id,e.cut_digest,e.valuation_digest);
    return new;
end $$;

create or replace function lts_automated_points.check_expansion_movement() returns trigger
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    permit authorizations; e expansion_cut_entries; binding expansion_authorization_cuts;
    reservation_row unified_entries; origin expansion_origins; v jsonb; previous_value jsonb; u text; actor text;
    old_minor numeric; next_minor numeric; accumulated numeric; positive_history numeric;
begin
 if exists(select from expansion_revisions r where r.valuation_digest=new.valuation_digest) then
  perform check_revision_movement(new.valuation_digest,new.authorization_id,new.previous_movement_digest,new.work_id,new.purpose_id);return new;
 end if;
    select * into strict permit from authorizations a where a.id=new.authorization_id;
    reservation_row:=require_unified_entry(new.valuation_digest,permit.evidence_digest);
    perform require_semantic_binding(new.valuation_digest,permit.evidence_digest);
    -- The normal apply_shadow path already holds result/pair and custody
    -- locks. Serialize expansion originals/units and bigint projection headroom.
    perform pg_advisory_xact_lock(270320,2);
    select * into strict binding from expansion_authorization_cuts a where a.authorization_id=new.authorization_id;
    perform expansion_assert(binding.cut_digest=(select c.expansion_cut from unified_cuts c where c.digest=reservation_row.cut_digest) and binding.work_id=new.work_id,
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

create or replace function lts_automated_points.check_unified_movement() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare a authorizations; e unified_entries; v valuations; u text; actor text; history numeric; balance numeric; share numeric; orig unified_origins; predecessor text;
begin
 if exists(select from expansion_revisions r where r.valuation_digest=new.valuation_digest) then
  -- The earlier expansion movement trigger has checked the exact same row.
  -- Recheck rather than permitting an unbound movement if trigger order changes.
  perform check_revision_movement(new.valuation_digest,new.authorization_id,new.previous_movement_digest,new.work_id,new.purpose_id);return new;
 end if;
    select * into strict a from authorizations where id=new.authorization_id;
    e:=require_unified_entry(new.valuation_digest,a.evidence_digest);
    -- Same final transaction lock as 046 (after native pair/custody locks).
    -- Serializes only shadow reservations, never checking/merging.
    perform pg_advisory_xact_lock(270320,2);
    select * into strict v from valuations where digest=new.valuation_digest;
    if e.purpose_id='expanded-recognition-shadow' then
        select previous_movement_digest into strict predecessor from expansion_cut_entries x where x.cut_digest=(select c.expansion_cut from unified_cuts c where c.digest=e.cut_digest) and x.valuation_digest=e.valuation_digest;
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

-- Bind all correction custody and authorization rows to the same external
-- checkpoint used by the qualified backup/restore procedure.
alter function lts_automated_points.strict_journal_digest() rename to strict_journal_digest_without_revisions;
create function lts_automated_points.strict_journal_digest() returns jsonb
language plpgsql stable security definer set search_path=pg_catalog,lts_automated_points set timezone='UTC' as $$
declare checkpoint_doc jsonb:=strict_journal_digest_without_revisions(); source_table regclass; row_count bigint; table_hash text; pin_doc jsonb:='{}'::jsonb;
begin
 foreach source_table in array array['expansion_revisions','expansion_revision_authorizations']::regclass[] loop
  execute format($query$ select count(*),math_hash(coalesce(string_agg(h,'' order by h collate "C"),'')) from
     (select math_hash(to_jsonb(row_data)::text) h from %s row_data limit 4097) bounded $query$,source_table) into row_count,table_hash;
  perform expansion_assert(row_count<=4096,'revision restore local bound');pin_doc:=pin_doc||jsonb_build_object(source_table::text,jsonb_build_array(row_count,table_hash));
 end loop;
 return checkpoint_doc||jsonb_build_object('journalDigest',math_hash((checkpoint_doc->>'journalDigest')||':'||pin_doc::text));
end $$;
revoke all on function lts_automated_points.require_revision_custody(),lts_automated_points.register_expansion_revision(text,text),lts_automated_points.require_expansion_revision(text,text,text),lts_automated_points.check_revision_movement(text,text,text,text,text),lts_automated_points.record_valuation(text,text,text),lts_automated_points.strict_journal_digest() from public;
grant execute on function lts_automated_points.register_expansion_revision(text,text) to lts_recognition_shadow_custodian;
grant execute on function lts_automated_points.record_valuation(text,text,text) to lts_automated_points_scorer;
commit;
