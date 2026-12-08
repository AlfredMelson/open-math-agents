-- OPTIONAL, fresh private shadow only. Preserve 046/049/050. Successors add
-- original expansion effects while old reservations may settle. No legacy,
-- new incumbent/marginal cut rotation, corrections or production issuance.
begin;
select lts_automated_points.require_shadow();
lock table lts_automated_points.unified_cuts,lts_automated_points.valuations,lts_automated_points.movements in access exclusive mode;
do $$ begin
 if exists(select from lts_automated_points.unified_cuts) or exists(select from lts_automated_points.valuations) then
  raise exception 'overlap qualification requires fresh private 050 journal';
 end if;
end $$;
create unique index overlap_one_valuation_reservation on lts_automated_points.unified_entries(valuation_digest);
-- Old reservations are never copied into new cuts. Global identities persist.
create unique index overlap_one_work_reservation on lts_automated_points.unified_entries(work_id);
create unique index overlap_one_effect_reservation on lts_automated_points.unified_entries(achievement_digest);
create unique index overlap_one_unit_reservation on lts_automated_points.unified_cut_units(unit_digest);
create table lts_automated_points.overlap_priority_cuts (
 digest text primary key, unified_cut text unique not null references lts_automated_points.unified_cuts(digest),
 parent_digest text unique references lts_automated_points.overlap_priority_cuts(digest), wire text not null
);
create table lts_automated_points.overlap_links (
 parent_cut text primary key references lts_automated_points.unified_cuts(digest),
 successor_cut text unique not null references lts_automated_points.unified_cuts(digest),
 opening_count bigint not null check(opening_count>=0), opening_tail text,
 opening_digest text not null
);
create table lts_automated_points.overlap_staged (
 expansion_cut text not null, valuation_digest text not null, payload text not null,
 primary key(expansion_cut,valuation_digest)
);
-- This guard is present only inside the atomic activation transaction. It is
-- never a committed state, and nobody except the definer can insert it.
create table lts_automated_points.overlap_promotions (
 singleton boolean primary key check(singleton), expansion_cut text not null
);
revoke all on lts_automated_points.overlap_priority_cuts,lts_automated_points.overlap_links,
 lts_automated_points.overlap_staged,lts_automated_points.overlap_promotions from public;

-- Recompute selected identities from the verified signed admission census.
-- Ed25519 verification and provider clock normalization remain external, as in
-- 046. SQL checks the same exact wire, membership, chronology and selection.
create function lts_automated_points.overlap_selected(priority_doc jsonb) returns jsonb
language sql immutable set search_path=pg_catalog,lts_automated_points as $$
 with obs as (
  select j.value->>'id' admission_id, j.value->'admission'->'body' a,
   j.value->'verdict'->'body' v,j.value->'effect'->'body' e
  from jsonb_array_elements(priority_doc->'admissions') j(value)
 ), normalized as (
  select o.*,o.e->>'effectDigest' effect_id,(o.a->>'admittedFrom')::bigint start_at,
   (o.a->>'admittedThrough')::bigint end_at,
   jsonb_build_array(o.a->>'actorId',o.a->>'artifactDigest',o.a->>'claimDigest',o.a->>'targetId') identity,
   case when o.v->>'status'='invalid' or o.e->>'claimant'='ineligible' then 'excluded'
    when o.v->>'status'='verified' and o.e->>'relationship'='established' and o.e->>'claimant'='eligible' then 'eligible'
    else 'unresolved' end disposition
  from obs o
 ), candidates as (
  select n.effect_id,n.identity,min(n.start_at) start_at,min(n.end_at) end_at
  from normalized n where n.disposition='eligible' group by n.effect_id,n.identity
 ), winners as (
  select c.*,i.value->>'policyDigest' policy_digest from candidates c
  cross join lateral jsonb_array_elements(priority_doc->'schedule'->'body'->'intervals') i(value)
  where (i.value->>'from')::bigint<=c.start_at and c.end_at<(i.value->>'before')::bigint
   and not exists(select from candidates other where other.effect_id=c.effect_id and other.identity<>c.identity and other.start_at<=c.end_at)
   and not exists(select from normalized pending where pending.effect_id=c.effect_id and pending.disposition='unresolved' and pending.start_at<=c.end_at)
 ), selections as (
  select w.effect_id,jsonb_build_object('actorId',w.identity->>0,'artifactDigest',w.identity->>1,
   'claimDigest',w.identity->>2,'targetId',w.identity->>3,'admittedFrom',w.start_at,'admittedThrough',w.end_at,'policyDigest',w.policy_digest,
   'admissionDigests',(select jsonb_agg(n.admission_id order by n.admission_id collate "C") from normalized n where n.effect_id=w.effect_id and n.identity=w.identity and n.disposition='eligible'),
   'verificationDigests',(select jsonb_agg(t.verification_id order by t.verification_id collate "C") from (select distinct n.v->>'verificationDigest' verification_id from normalized n where n.effect_id=w.effect_id and n.identity=w.identity and n.disposition='eligible') t),
   'verificationTimes',(select jsonb_agg((n.v->>'checkedAt')::bigint order by (n.v->>'checkedAt')::bigint) from normalized n where n.effect_id=w.effect_id and n.identity=w.identity and n.disposition='eligible')) selection
  from winners w
 )
 select coalesce(jsonb_agg(jsonb_build_object('effectDigest',s.effect_id,'selection',s.selection) order by s.effect_id collate "C"),'[]'::jsonb) from selections s
$$;

create function lts_automated_points.overlap_validate_priority(priority_wire text,priority_digest text,prior_digest text) returns jsonb
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare priority_doc jsonb; old_doc jsonb; admission_row jsonb; admission_body jsonb; verdict_body jsonb; effect_body jsonb;
 signed_cut_body jsonb; computed_members jsonb; selected_doc jsonb; previous_wire text;
begin
 perform require_mathematical_custody();
 perform expansion_assert(octet_length(priority_wire) between 1 and 2097152 and math_hash(priority_wire)=priority_digest,'overlap priority bytes changed');
 priority_doc:=priority_wire::jsonb;
 perform expansion_assert(expansion_canonical(priority_doc)=priority_wire and priority_doc->>'schema'='lts.recognition.overlap-priority.v1'
   and priority_doc->>'mode'='synthetic-shadow-only' and priority_doc->'earned'='false'::jsonb
   and (priority_doc->>'parentPriorityDigest') is not distinct from prior_digest
   and priority_doc->>'priorityCutDigest'=expansion_fact_digest(priority_doc->'cut','priority-source-cut')
   and priority_doc->>'scheduleDigest'=expansion_fact_digest(priority_doc->'schedule','priority-policy-schedule')
   and jsonb_typeof(priority_doc->'admissions')='array' and jsonb_array_length(priority_doc->'admissions') between 1 and 256
   and jsonb_typeof(priority_doc->'decisions')='array' and jsonb_array_length(priority_doc->'decisions')<=256
   and expansion_int(priority_doc->'through',1,9007199254740991)<=expansion_int(priority_doc->'asOf',1,9007199254740991),'invalid overlap priority pin');
 signed_cut_body:=priority_doc->'cut'->'body';
 perform expansion_assert(signed_cut_body->'complete'='true'::jsonb and signed_cut_body->'repositoryId'=priority_doc->'repositoryId'
   and signed_cut_body->>'scopeDigest'=priority_doc->>'scopeDigest' and signed_cut_body->>'clockDomainDigest'=priority_doc->>'clockDomainDigest'
   and signed_cut_body->>'scheduleDigest'=priority_doc->>'scheduleDigest' and signed_cut_body->'through'=priority_doc->'through'
   and signed_cut_body->'channels'=priority_doc->'channels' and priority_doc->'schedule'->'body'->>'clockDomainDigest'=priority_doc->>'clockDomainDigest'
   and (select jsonb_agg(c.value->>'channel' order by c.ord) from jsonb_array_elements(priority_doc->'channels') with ordinality c(value,ord))='["github-pr","registered-branch","site-receipt"]'::jsonb
   and not exists(select from jsonb_array_elements(priority_doc->'channels') c(value) where c.value->'complete' is distinct from 'true'::jsonb
     or expansion_int(c.value->'through',1,9007199254740991)<(priority_doc->>'through')::numeric or (c.value->>'through')::numeric>(priority_doc->>'asOf')::numeric), 'overlap priority cut or channel coverage differs');
 perform expansion_assert((select count(distinct j.value->>'id') from jsonb_array_elements(priority_doc->'admissions') j(value))=jsonb_array_length(priority_doc->'admissions'), 'overlap duplicate admission');
 for admission_row in select j.value from jsonb_array_elements(priority_doc->'admissions') j(value) loop
  admission_body:=admission_row->'admission'->'body';verdict_body:=admission_row->'verdict'->'body';effect_body:=admission_row->'effect'->'body';
  perform expansion_assert(admission_row->>'id'=expansion_fact_digest(admission_row->'admission','priority-admission:'||(admission_body->>'channel'))
    and admission_body->>'channel' in ('github-pr','registered-branch','site-receipt') and admission_body->'live'='true'::jsonb
    and admission_body->'repositoryId'=priority_doc->'repositoryId' and admission_body->>'scopeDigest'=priority_doc->>'scopeDigest'
    and admission_body->>'clockDomainDigest'=priority_doc->>'clockDomainDigest'
    and expansion_int(admission_body->'admittedFrom',1,9007199254740991)<=expansion_int(admission_body->'admittedThrough',1,9007199254740991)
    and (admission_body->>'admittedThrough')::numeric<=(priority_doc->>'through')::numeric
    and verdict_body->>'admissionDigest'=admission_row->>'id' and verdict_body->>'artifactDigest'=admission_body->>'artifactDigest'
    and verdict_body->>'claimDigest'=admission_body->>'claimDigest' and verdict_body->>'status' in ('unresolved','verified','invalid')
    and (case when verdict_body->>'status'='unresolved' then verdict_body->'checkedAt'='null'::jsonb and verdict_body->'verificationDigest'='null'::jsonb
      else expansion_int(verdict_body->'checkedAt',1,9007199254740991)>=(admission_body->>'admittedThrough')::numeric and (verdict_body->>'checkedAt')::numeric<=(priority_doc->>'asOf')::numeric and expansion_digest(verdict_body->>'verificationDigest') end)
    and effect_body->>'admissionDigest'=admission_row->>'id' and effect_body->>'verdictDigest'=expansion_fact_digest(admission_row->'verdict','priority-verdict')
    and expansion_digest(expansion_fact_digest(admission_row->'effect','priority-semantic-effect'))
    and effect_body->>'relationship' in ('established','possible','unknown') and effect_body->>'claimant' in ('eligible','ineligible','unresolved')
    and (expansion_digest(effect_body->>'effectDigest') or (effect_body->'effectDigest'='null'::jsonb and (verdict_body->>'status'='invalid' or effect_body->>'claimant'='ineligible'))),
    'overlap admission or verification binding differs');
 end loop;
 select jsonb_agg(m.digest order by m.digest collate "C") into computed_members from (
  select expansion_hash(jsonb_build_array('lts.priority.entry.v1',j.value-'id'::text)) digest from jsonb_array_elements(priority_doc->'admissions') j(value)) m;
 perform expansion_assert(computed_members=signed_cut_body->'members','overlap complete admission membership differs');
 -- Same exact artifact cannot carry contradictory final verdicts or competing
 -- nonexcluded effects, even if a different actor submitted it.
 perform expansion_assert(not exists(select from jsonb_array_elements(priority_doc->'admissions') l(value)
   cross join jsonb_array_elements(priority_doc->'admissions') r(value)
   where l.value->>'id'<r.value->>'id' and l.value->'admission'->'body'->>'artifactDigest'=r.value->'admission'->'body'->>'artifactDigest'
     and l.value->'admission'->'body'->>'claimDigest'=r.value->'admission'->'body'->>'claimDigest'
     and l.value->'admission'->'body'->>'targetId'=r.value->'admission'->'body'->>'targetId'
     and ((l.value->'verdict'->'body'->>'status' in ('verified','invalid') and r.value->'verdict'->'body'->>'status' in ('verified','invalid')
       and l.value->'verdict'->'body'->>'status'<>r.value->'verdict'->'body'->>'status') or
       (l.value->'verdict'->'body'->>'status'<>'invalid' and r.value->'verdict'->'body'->>'status'<>'invalid'
        and l.value->'effect'->'body'->>'claimant'<>'ineligible' and r.value->'effect'->'body'->>'claimant'<>'ineligible'
        and l.value->'effect'->'body'->>'effectDigest' is distinct from r.value->'effect'->'body'->>'effectDigest'))), 'overlap contradictory exact artifact');
 selected_doc:=overlap_selected(priority_doc);
 perform expansion_assert(selected_doc=(select coalesce(jsonb_agg(jsonb_build_object('effectDigest',j.value->>'effectDigest','selection',j.value->'selection') order by (j.value->>'effectDigest') collate "C"),'[]'::jsonb)
  from jsonb_array_elements(priority_doc->'decisions') j(value) where j.value->>'status'='priority-selected'), 'overlap independently derived priority differs');
 if prior_digest is not null then
  select p.wire into strict previous_wire from overlap_priority_cuts p where p.digest=prior_digest;
  old_doc:=previous_wire::jsonb;
  perform expansion_assert(old_doc->'repositoryId'=priority_doc->'repositoryId' and old_doc->>'scopeDigest'=priority_doc->>'scopeDigest'
    and old_doc->>'clockDomainDigest'=priority_doc->>'clockDomainDigest' and old_doc->>'scheduleDigest'=priority_doc->>'scheduleDigest'
    and (priority_doc->>'through')::bigint>(old_doc->>'through')::bigint and (priority_doc->>'asOf')::bigint>=(old_doc->>'asOf')::bigint
    and not exists(select from jsonb_array_elements(old_doc->'channels') p(value) join jsonb_array_elements(priority_doc->'channels') n(value) on p.value->>'channel'=n.value->>'channel'
      where (n.value->>'through')::bigint<(p.value->>'through')::bigint), 'overlap priority frontier changed or regressed');
  perform expansion_assert(not exists(select from jsonb_array_elements(old_doc->'admissions') p(value) left join jsonb_array_elements(priority_doc->'admissions') n(value) on p.value->>'id'=n.value->>'id'
    where n.value is null or p.value->'admission'<>n.value->'admission'
     or (p.value->'verdict'->'body'->>'status'<>'unresolved' and p.value->'verdict'<>n.value->'verdict')
     or (p.value->'effect'->'body'->>'effectDigest' is not null and p.value->'effect'->'body'->>'effectDigest' is distinct from n.value->'effect'->'body'->>'effectDigest')
     or (p.value->'effect'->'body'->>'relationship'='established' and n.value->'effect'->'body'->>'relationship'<>'established')
     or (p.value->'effect'->'body'->>'claimant'<>'unresolved' and p.value->'effect'->'body'->>'claimant'<>n.value->'effect'->'body'->>'claimant')), 'overlap prior admission omitted or changed');
  perform expansion_assert(not exists(select from jsonb_array_elements(priority_doc->'admissions') n(value) where (n.value->'admission'->'body'->>'admittedFrom')::bigint<=(old_doc->>'through')::bigint
    and not exists(select from jsonb_array_elements(old_doc->'admissions') p(value) where p.value->>'id'=n.value->>'id')), 'overlap backdated or omitted earlier admission');
 end if;
 return priority_doc;
end $$;

-- Verify every selected expansion effect is either a permanently reserved old
-- entry with unchanged priority or an exact new entry. Pending/held effects do
-- not open a reservation; their admissions stay in the durable snapshot.
create function lts_automated_points.overlap_validate_mapping(priority_doc jsonb,cut_doc jsonb,priority_digest text) returns void
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare selected_doc jsonb:=overlap_selected(priority_doc); ignored text[]:=array['admissionDigests','verificationDigests','verificationTimes'];
begin
 perform expansion_assert(cut_doc->>'censusDigest'=expansion_hash(jsonb_build_array('lts.overlap.census.v1',priority_digest,cut_doc->'entries')), 'overlap custody census not bound to priority pin');
 perform expansion_assert(not exists(select from unified_entries old_entry where old_entry.purpose_id='expanded-recognition-shadow' and not exists(
   select from jsonb_array_elements(selected_doc) s(value) where s.value->>'effectDigest'=old_entry.achievement_digest
     and ((s.value->'selection')-ignored)=((old_entry.entry->'selection')-ignored))), 'overlap reserved priority changed');
 perform expansion_assert(not exists(select from jsonb_array_elements(cut_doc->'entries') n(value) where n.value->>'purposeId'='expanded-recognition-shadow' and not exists(
   select from jsonb_array_elements(selected_doc) s(value) where s.value->>'effectDigest'=n.value->>'effectDigest' and s.value->'selection'=n.value->'selection'
     and n.value->>'priorityCutDigest'=priority_doc->>'priorityCutDigest')), 'overlap candidate not selected');
 perform expansion_assert(not exists(select from jsonb_array_elements(selected_doc) s(value) where not exists(
   select from unified_entries old_entry where old_entry.purpose_id='expanded-recognition-shadow' and old_entry.achievement_digest=s.value->>'effectDigest')
   and not exists(select from jsonb_array_elements(cut_doc->'entries') n(value) where n.value->>'purposeId'='expanded-recognition-shadow' and n.value->>'effectDigest'=s.value->>'effectDigest')), 'overlap selected effect omitted');
end $$;

-- Bind the priority clock and policy window to the exact expansion scorer
-- receipts, not an unrelated clock with coincidentally equal ordinals.
create function lts_automated_points.overlap_validate_expansion_clock(priority_doc jsonb,expansion_digest_key text) returns void
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare bundle_doc jsonb; policy_doc jsonb; selected_policy text;
begin
 select c.input_wire::jsonb into strict bundle_doc from expansion_cuts c where c.digest=expansion_digest_key;
 policy_doc:=(bundle_doc->>'policyWire')::jsonb;selected_policy:=bundle_doc->'plan'->>'policyDigest';
 perform expansion_assert(policy_doc->>'clockDomainDigest'=priority_doc->>'clockDomainDigest'
  and priority_doc->'schedule'->'body'->'intervals'=jsonb_build_array(jsonb_build_object('from',policy_doc->'effectiveFrom','before',policy_doc->'effectiveBefore','policyDigest',selected_policy))
  and not exists(select from jsonb_array_elements(bundle_doc->'packets') j(value) where j.value->'packet'->'clock'->'body'->>'clockDomainDigest' is distinct from priority_doc->>'clockDomainDigest'), 'overlap expansion clock or policy interval differs');
end $$;

-- Only the independent scorer may stage exact bytes; staging never touches
-- the real valuation, movement or balance tables. Activation rederives every
-- staged payload using 046 and atomically promotes the exact matching bytes.
create function lts_automated_points.stage_overlap_valuation(target_expansion text,payload_wire text,payload_digest text) returns boolean
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare payload_doc jsonb; saved_wire text;
begin
 perform require_mathematical_custody();
 perform pg_advisory_xact_lock(270320,3);
 perform expansion_assert(exists(select from unified_state s join unified_cuts c on c.digest=s.active_cut join expansion_state x on x.active_cut=c.expansion_cut where s.singleton and x.fenced)
   and expansion_digest(target_expansion) and octet_length(payload_wire) between 1 and 65536 and math_hash(payload_wire)=payload_digest,'invalid overlap staging');
 payload_doc:=payload_wire::jsonb;
 perform expansion_assert(expansion_canonical(payload_doc)=payload_wire and payload_doc->>'purposeId'='expanded-recognition-shadow'
   and not exists(select from unified_entries e where e.valuation_digest=payload_digest or e.work_id=payload_doc->>'workId' or e.achievement_digest=payload_doc->>'achievementDigest')
   and ((select count(*) from overlap_staged)<512 or exists(select from overlap_staged t where t.expansion_cut=target_expansion and t.valuation_digest=payload_digest)),'overlap staging conflicts or exceeds bound');
 insert into overlap_staged values(target_expansion,payload_digest,payload_wire) on conflict do nothing;
 select t.payload into strict saved_wire from overlap_staged t where t.expansion_cut=target_expansion and t.valuation_digest=payload_digest;
 perform expansion_assert(saved_wire=payload_wire,'overlap staged bytes changed');return true;
end $$;

alter function lts_automated_points.activate_unified_cut(text,text) rename to activate_unified_cut_before_overlap;
revoke execute on function lts_automated_points.activate_unified_cut_before_overlap(text,text) from lts_recognition_shadow_custodian;
revoke execute on function lts_automated_points.begin_unified_rotation(text) from lts_recognition_shadow_custodian;
create function lts_automated_points.activate_overlap_opening(cut_wire text,cut_digest text,priority_wire text,priority_digest text) returns boolean
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare priority_doc jsonb;
begin
 perform require_shadow();perform 1 from lts_recognition_shadow_control.scope where singleton for share;
 perform pg_advisory_xact_lock(270311,0);perform require_mathematical_custody();
 if exists(select from overlap_priority_cuts p where p.unified_cut=cut_digest and p.digest=priority_digest and p.wire=priority_wire)
    and (select active_cut from unified_state where singleton)=cut_digest and math_hash(cut_wire)=cut_digest then return false;end if;
 perform expansion_assert(not exists(select from unified_cuts),'overlap opening already sealed');
 priority_doc:=overlap_validate_priority(priority_wire,priority_digest,null);
 perform overlap_validate_mapping(priority_doc,cut_wire::jsonb,priority_digest);
 perform overlap_validate_expansion_clock(priority_doc,cut_wire::jsonb->>'expansionCutDigest');
 perform expansion_assert(activate_unified_cut_before_overlap(cut_wire,cut_digest),'overlap opening not installed');
 insert into overlap_priority_cuts values(priority_digest,cut_digest,null,priority_wire);return true;
end $$;

create function lts_automated_points.activate_overlap_successor(p_expected_parent text,p_exp_wire text,p_exp_digest text,p_coverage_wire text,p_coverage_digest text,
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
   and not exists(select from contribution_points_v1.events) and not exists(select from unified_rotations), 'overlap parent not active or retired');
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

-- Final writer gate: the newest active pointer is a global enable/withdraw
-- switch, not a reason to retire an independently reserved older receipt.
create or replace function lts_automated_points.require_unified_entry(result_digest text,accounting_fact text) returns lts_automated_points.unified_entries
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare reservation_row unified_entries;
begin
 perform require_mathematical_custody();
 perform expansion_assert(exists(select from unified_state s join unified_cuts c on c.digest=s.active_cut
  join expansion_state x on x.active_cut=c.expansion_cut join overlap_priority_cuts p on p.unified_cut=c.digest where s.singleton and x.fenced),'overlap active cut unavailable');
 select e.* into reservation_row from unified_entries e where e.valuation_digest=result_digest and e.accounting_digest=accounting_fact;
 perform expansion_assert(reservation_row.valuation_digest is not null,'overlap exact reserved receipt required');return reservation_row;
end $$;
create or replace function lts_automated_points.check_unified_valuation() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
begin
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
 if exists(select from valuations v where v.digest=new.valuation_digest and v.purpose_id='expanded-recognition-shadow') then
  reservation_row:=require_unified_entry(new.valuation_digest,new.evidence_digest);
  perform require_semantic_binding(new.valuation_digest,new.evidence_digest);
  select e.* into strict expansion_row from expansion_cut_entries e join unified_cuts c on c.expansion_cut=e.cut_digest
   where c.digest=reservation_row.cut_digest and e.valuation_digest=new.valuation_digest and e.accounting_digest=new.evidence_digest;
  perform expansion_assert(new.previous_movement_digest is not distinct from expansion_row.previous_movement_digest,'overlap expansion authorization lineage changed');
  insert into expansion_authorization_cuts values(new.id,expansion_row.cut_digest,expansion_row.work_id);
 end if;return new;
end $$;

create or replace function lts_automated_points.check_expansion_movement() returns trigger
language plpgsql security definer set search_path = pg_catalog, lts_automated_points as $$
declare
    permit authorizations; e expansion_cut_entries; binding expansion_authorization_cuts;
    reservation_row unified_entries; origin expansion_origins; v jsonb; previous_value jsonb; u text; actor text;
    old_minor numeric; next_minor numeric; accumulated numeric; positive_history numeric;
begin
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
create or replace function lts_automated_points.pin_unified_authorization() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare e unified_entries; predecessor text;
begin
    e:=require_unified_entry(new.valuation_digest,new.evidence_digest);
    if e.purpose_id='expanded-recognition-shadow' then
        select previous_movement_digest into strict predecessor from expansion_cut_entries x where x.cut_digest=(select c.expansion_cut from unified_cuts c where c.digest=e.cut_digest) and x.valuation_digest=e.valuation_digest;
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
-- Extend external checkpoint commitment to the admission chain, atomic links
-- and preposted scorer bytes. Existing quarantine still stops all writers.
alter function lts_automated_points.strict_journal_digest() rename to strict_journal_digest_without_overlap;
create function lts_automated_points.strict_journal_digest() returns jsonb
language plpgsql stable security definer set search_path=pg_catalog,lts_automated_points set timezone='UTC' as $$
declare checkpoint_doc jsonb:=strict_journal_digest_without_overlap(); source_table regclass; row_count bigint; table_hash text; pin_doc jsonb:='{}'::jsonb;
begin
 foreach source_table in array array['overlap_priority_cuts','overlap_links','overlap_staged','overlap_promotions']::regclass[] loop
  execute format($query$ select count(*),math_hash(coalesce(string_agg(h,'' order by h collate "C"),'')) from
     (select math_hash(to_jsonb(row_data)::text) h from %s row_data limit 4097) bounded $query$,source_table) into row_count,table_hash;
  perform expansion_assert(row_count<=4096,'overlap restore local bound');pin_doc:=pin_doc||jsonb_build_object(source_table::text,jsonb_build_array(row_count,table_hash));
 end loop;
 return checkpoint_doc||jsonb_build_object('journalDigest',math_hash((checkpoint_doc->>'journalDigest')||':'||pin_doc::text));
end $$;
revoke all on function lts_automated_points.overlap_selected(jsonb),lts_automated_points.overlap_validate_priority(text,text,text),
 lts_automated_points.overlap_validate_mapping(jsonb,jsonb,text),lts_automated_points.overlap_validate_expansion_clock(jsonb,text),lts_automated_points.stage_overlap_valuation(text,text,text),
 lts_automated_points.activate_overlap_opening(text,text,text,text),lts_automated_points.activate_overlap_successor(text,text,text,text,text,text,text,text,text),
 lts_automated_points.strict_journal_digest() from public;
grant execute on function lts_automated_points.stage_overlap_valuation(text,text,text) to lts_automated_points_scorer;
grant execute on function lts_automated_points.activate_overlap_opening(text,text,text,text),
 lts_automated_points.activate_overlap_successor(text,text,text,text,text,text,text,text,text) to lts_recognition_shadow_custodian;
commit;
