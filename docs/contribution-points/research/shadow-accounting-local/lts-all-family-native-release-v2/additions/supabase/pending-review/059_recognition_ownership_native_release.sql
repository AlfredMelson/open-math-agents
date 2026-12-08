-- One exact, bounded, disposable ownership-corrected publication only.
-- Install after successful 058 staging and 047 rate registration. Retain the
-- projection-withdrawal constraint, all accounting writers and rotation fences.
-- No parallel ledger, no production authority, no unrestricted renewal.
begin;
select lts_automated_points.require_shadow();
select lts_automated_points.expansion_assert(not exists(select from lts_recognition_delta.cuts)
  and (select withdrawn from lts_recognition_projection.publication where singleton), 'ownership release requires fenced staging');
alter table lts_automated_points.policies drop constraint policies_rule_id_check;
alter table lts_automated_points.policies add constraint policies_rule_id_check check (
 rule_id in ('E02-matched-cpu-v1','mathematical-verified-units-v1','e01-marginal-cumulative-v1') or
 (rule_id ~ '^expansion-[a-f][0-9]{2}-v1$' and lts_automated_points.expansion_engine(upper(substring(rule_id from 11 for 3))) is not null));
-- Register the sealed ordinary cumulative schedule for policy-set membership.
-- These are NOT individual marginal rates; 049 and independent replay compute
-- the actual marginal difference, which can fall outside these denominations.
create function lts_automated_points.register_marginal_publication_policy(expected_cut text) returns text
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare marginal_doc jsonb; policy_digest text;
begin
 perform require_mathematical_custody();
 select c.wire::jsonb into strict marginal_doc from marginal_cuts c where c.digest=expected_cut;
 perform expansion_assert(math_hash((select c.wire from marginal_cuts c where c.digest=expected_cut))=expected_cut,'marginal publication custody changed');
 policy_digest:=expansion_fact_digest(marginal_doc->'policy','e01-marginal-policy');
 perform expansion_assert(marginal_doc->'policy'->'body'->>'mode'='synthetic-shadow-only' and marginal_doc->'earned'='false'::jsonb,'invalid marginal publication policy');
 insert into policies select 'lts-e01-marginal-shadow','fixture-e01-marginal-v1',policy_digest,'e01-marginal-cumulative-v1',rates.band,rates.minor
 from (values ('limited',50),('substantive',300),('material',1000),('major',2000)) rates(band,minor) on conflict do nothing;
 return policy_digest;
end $$;
revoke all on function lts_automated_points.register_marginal_publication_policy(text) from public;

create table lts_recognition_delta.ownership_release_pin (
 singleton boolean primary key check(singleton),
 epoch bigint not null, scope_digest text not null, policy_digest text not null, policy_set_digest text not null,
 authority_digest text not null, state_digest text not null, through_revision bigint not null,
 member_count bigint not null, member_digest text not null, activity_digest text not null,
 mathematical_policies jsonb not null, expansion_policies jsonb not null, marginal_policies jsonb not null
);
revoke all on lts_recognition_delta.ownership_release_pin from public;
-- Prevent two concurrent preparations from producing competing cuts even if
-- each trigger observes an empty table. This is NOT a production cut limit.
create unique index ownership_single_rehearsal_cut on lts_recognition_delta.cuts ((true));

-- Whole-state check is intentionally bounded to the disposable fixture, not a
-- scalable production per-request scheme. Exclude pointer generation/expiry and
-- derived publication tables; those are independently checked after publishing.
create function lts_recognition_delta.ownership_release_state(p_scope text) returns text
language plpgsql stable security definer set search_path=pg_catalog,lts_recognition_delta set timezone='UTC' as $$
#variable_conflict error
declare state_doc jsonb;
begin
 perform lts_automated_points.require_shadow();
 if not exists(select from lts_automated_points.unified_state s
    join lts_automated_points.unified_cuts c on c.digest=s.active_cut
    join lts_automated_points.expansion_state x on x.active_cut=c.expansion_cut
    join lts_automated_points.overlap_priority_cuts k on k.unified_cut=c.digest
    cross join lts_recognition_shadow_control.scope ctrl
    where s.singleton and x.fenced and ctrl.singleton and not ctrl.paused)
   or exists(select from lts_automated_points.strict_restore where quarantine_epoch is not null)
   or not lts_automated_points.legacy_bridge_valid()
   or not atomic_membership_available() or not exact_coverage()
   or exists(select from lts_recognition_projection.outbox where projected_at is null)
   or (select withdrawn from lts_recognition_projection.publication where singleton) is distinct from true
   or (select count(*) from lts_recognition_records.scopes)<>1
   or (select count(*) from lts_recognition_records.records) not between 1 and 256
   or (select count(*) from lts_recognition_records.contributors)>5120
   or (select count(*) from events)>4096
   or (select count(*) from lts_recognition_projection.beneficiary_activity)>10240
   or (select count(*) from lts_recognition_projection.beneficiary_totals)>5120 then return null;end if;
 select jsonb_build_object(
  'journal',lts_automated_points.strict_journal_digest(),
  'scope',(select to_jsonb(s) from lts_recognition_records.scopes s where s.scope=p_scope),
  'records',(select jsonb_agg(to_jsonb(r) order by r.id collate "C") from lts_recognition_records.records r),
  'index',(select jsonb_agg(to_jsonb(i) order by i.work collate "C",i.handle collate "C") from lts_recognition_records.contributors i),
  'activity',(select jsonb_agg(to_jsonb(a) order by a.movement_sequence,a.beneficiary_id collate "C") from lts_recognition_projection.beneficiary_activity a),
  'totals',(select jsonb_agg(to_jsonb(t) order by t.beneficiary_id collate "C") from lts_recognition_projection.beneficiary_totals t),
  'events',(select jsonb_agg(to_jsonb(e) order by e.movement_sequence) from events e),
  'revisions',(select jsonb_agg(to_jsonb(r) order by r.revision) from revisions r),
  'projectionRevision',(select revision from lts_recognition_projection.projection_checkpoint where singleton),
  'pointer',(select jsonb_build_array(p.epoch,p.scope_digest) from pointer p where p.singleton),
  'coverage',(select p.scope_digest from pointer p where p.singleton and p.scope_digest=p_scope)) into state_doc;
 if state_doc->'scope'='null'::jsonb or state_doc->'coverage'='null'::jsonb then return null;end if;
 return lts_automated_points.math_hash(state_doc::text);
end $$;

-- Owner-only exact staging approval. Called only after independently retaining
-- the qualified journal/record census and pinning the ordinary 041 policy set.
create function lts_recognition_delta.pin_ownership_release(p_cut text,p_checkpoint text,p_scope text,p_epoch bigint,
 p_manifest text,p_audience text,p_math text,p_authority text) returns boolean
language plpgsql security invoker set search_path=pg_catalog,lts_recognition_delta set timezone='UTC' as $$
#variable_conflict error
declare doc jsonb; staged jsonb; expected_index jsonb; actual_index jsonb; scope_row lts_recognition_records.scopes;
 seal publication_policy_sets; expected_policies text[]; state_key text; count_members bigint; through bigint;
 member_key text; activity_key text; math_list jsonb; expansion_list jsonb; marginal_list jsonb;
begin
 perform lts_automated_points.require_shadow();
 perform lts_automated_points.expansion_assert(not exists(select from cuts) and not exists(select from ownership_release_pin), 'ownership release already prepared');
 perform lts_automated_points.expansion_assert(p_audience is not null and octet_length(p_audience)<=16000 and p_math is not null and octet_length(p_math)<=500000, 'invalid ownership release input');
 doc:=lts_recognition_records.ownership_stage_document(p_cut,p_checkpoint,p_math::jsonb);
 select * into strict scope_row from lts_recognition_records.scopes s where s.scope=p_scope;
 select jsonb_agg(r.record order by r.id collate "C") into staged from lts_recognition_records.records r where r.scope=p_scope;
 select coalesce(jsonb_agg(jsonb_build_array(r.item->>'id',a.item->>'handle') order by (r.item->>'id') collate "C",(a.item->>'handle') collate "C"),'[]'::jsonb)
 into expected_index from jsonb_array_elements(doc->'records') r(item) cross join lateral jsonb_array_elements(r.item->'contributors') a(item);
 select coalesce(jsonb_agg(jsonb_build_array(i.work,i.handle) order by i.work collate "C",i.handle collate "C"),'[]'::jsonb)
 into actual_index from lts_recognition_records.contributors i where i.scope=p_scope;
 perform lts_automated_points.expansion_assert(staged=doc->'records' and expected_index=actual_index
   and p_audience::jsonb=doc->'audience' and scope_row.manifest=p_manifest and scope_row.policy=doc->>'policy'
   and p_scope=lts_automated_points.math_hash('local-shadow-publication:'||p_manifest||':'||scope_row.policy||':'||p_audience)
   and not exists(select from lts_recognition_records.records r where r.scope=p_scope and
     (r.id,r.target,r.status) is distinct from (r.record->>'id',r.record->>'targetId',r.record->>'status')), 'ownership release staged census differs');
 select * into strict seal from publication_policy_sets s where s.epoch=p_epoch and s.scope_digest=p_scope and s.anchor_digest=scope_row.policy;
 select array_agg(q.digest order by q.digest collate "C") into expected_policies from (
  select distinct r.item->'valuation'->>'policyDigest' digest from jsonb_array_elements(staged) r(item)) q;
 perform lts_automated_points.expansion_assert(seal.policy_digests=expected_policies and seal.custody_digest=p_authority
   and exists(select from pointer p where p.singleton and p.epoch=p_epoch and p.scope_digest=p_scope and p.generation is null), 'ownership release policy or scope differs');
 select count(*),lts_automated_points.math_hash(coalesce(string_agg(e.movement_sequence::text||':'||e.movement_digest||chr(10),'' order by e.movement_sequence),''))
 into count_members,member_key from events e;
 select revision into strict through from lts_recognition_projection.projection_checkpoint where singleton;
 perform lts_automated_points.expansion_assert(count_members=(select count(*) from lts_automated_points.movements)
  and count_members=(select count(*) from lts_recognition_projection.outbox) and count_members>0
  and not exists(select from events e full join lts_automated_points.movements m on (e.movement_sequence,e.movement_digest)=(m.sequence,m.digest)
    where e.movement_sequence is null or m.sequence is null or e.revision>through or e.revision<1), 'ownership release membership differs');
 select lts_automated_points.math_hash(coalesce(string_agg(a.movement_sequence::text||':'||a.beneficiary_id||':'||a.delta_minor::text||chr(10),'' order by a.movement_sequence,a.beneficiary_id collate "C"),''))
 into activity_key from lts_recognition_projection.beneficiary_activity a;
 select jsonb_agg(q.item order by q.item->>'digest') into math_list from (
  select distinct jsonb_build_object('revision',r.item->'valuation'->>'policyRevision','digest',r.item->'valuation'->>'policyDigest') item from jsonb_array_elements(staged) r(item) where r.item->>'id' like 'mathematical:%') q;
 select jsonb_agg(q.item order by q.item->>'digest') into expansion_list from (
  select distinct jsonb_build_object('revision',r.item->'valuation'->>'policyRevision','digest',r.item->'valuation'->>'policyDigest') item from jsonb_array_elements(staged) r(item) where r.item->>'id' like 'expanded:%') q;
 select jsonb_agg(q.item order by q.item->>'digest') into marginal_list from (
  select distinct jsonb_build_object('revision',r.item->'valuation'->>'policyRevision','digest',r.item->'valuation'->>'policyDigest') item from jsonb_array_elements(staged) r(item) where r.item->>'id' like 'e01m:%') q;
 state_key:=ownership_release_state(p_scope);
 perform lts_automated_points.expansion_assert(state_key is not null and jsonb_array_length(math_list)>=1 and jsonb_array_length(expansion_list)>=1 and jsonb_array_length(marginal_list)=1,'ownership release incomplete native policy state');
 insert into ownership_release_pin values(true,p_epoch,p_scope,scope_row.policy,seal.digest,p_authority,state_key,through,count_members,member_key,activity_key,math_list,expansion_list,marginal_list);
 return true;
end $$;

-- Retain the 056 trigger; replace its unconditional denial with the exact,
-- one-shot approval. Every other cut and every update is still prohibited.
create or replace function lts_automated_points.block_ownership_rehearsal_publication() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
#variable_conflict error
declare approved lts_recognition_delta.ownership_release_pin;
begin
 perform require_shadow();
 select * into approved from lts_recognition_delta.ownership_release_pin where singleton;
 if tg_op<>'INSERT' or not found or exists(select from lts_recognition_delta.cuts)
  or (new.epoch,new.scope_digest,new.policy_digest,new.policy_set_digest,new.through_revision,new.new_count,new.member_count,new.delta_digest,new.member_digest)
   is distinct from (approved.epoch,approved.scope_digest,approved.policy_digest,approved.policy_set_digest,approved.through_revision,approved.member_count,approved.member_count,approved.member_digest,approved.member_digest)
  or new.base_generation is not null or new.base_revision is distinct from 0::bigint
  or lts_recognition_delta.ownership_release_state(approved.scope_digest) is distinct from approved.state_digest
  then raise exception 'ownership correction reader not qualified';end if;
 return new;
end $$;

create function lts_recognition_delta.ownership_receipt_guard() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_recognition_delta as $$
#variable_conflict error
declare approved ownership_release_pin;
begin
 perform lts_automated_points.require_shadow();
 select * into approved from ownership_release_pin where singleton;
 if tg_op<>'INSERT' or not found or not exists(select from cuts c where c.generation=new.generation and c.epoch=approved.epoch and c.scope_digest=approved.scope_digest)
   or new.activity_digest is distinct from approved.activity_digest
   or ownership_release_state(approved.scope_digest) is distinct from approved.state_digest
   then raise exception 'ownership receipt does not match exact approved activity';end if;
 return new;
end $$;
create trigger ownership_exact_receipt before insert or update or delete on lts_recognition_delta.receipts
 for each row execute function lts_recognition_delta.ownership_receipt_guard();

-- The existing 034 publisher is still responsible for receipt verification and
-- writing its normal derived activity, totals and pointer. Check its output in
-- both directions against the already independently reconciled projection.
create function lts_recognition_delta.ownership_published_matches(p_epoch bigint,p_generation bigint,p_scope text,p_authority text) returns boolean
language plpgsql stable security definer set search_path=pg_catalog,lts_recognition_delta as $$
#variable_conflict error
declare approved ownership_release_pin;
begin
 select * into approved from ownership_release_pin where singleton;
 if not found or (p_epoch,p_scope,p_authority) is distinct from (approved.epoch,approved.scope_digest,approved.authority_digest)
   or ownership_release_state(p_scope) is distinct from approved.state_digest
   or not exists(select from cuts c join receipts r using(generation) where c.generation=p_generation
    and (c.epoch,c.scope_digest,c.policy_digest,c.policy_set_digest,c.through_revision,c.member_count,c.member_digest,r.activity_digest)
      =(approved.epoch,approved.scope_digest,approved.policy_digest,approved.policy_set_digest,approved.through_revision,approved.member_count,approved.member_digest,approved.activity_digest)) then return false;end if;
 return not exists(select from (
   select a.movement_sequence,a.beneficiary_id,a.delta_minor from activity a where a.epoch=p_epoch) p
  full join lts_recognition_projection.beneficiary_activity a using(movement_sequence,beneficiary_id)
  where p.delta_minor is distinct from a.delta_minor)
  and not exists(select from (select t.beneficiary_id,t.amount_minor from totals t where t.epoch=p_epoch) p
   full join (select t.beneficiary_id,t.amount_minor from lts_recognition_projection.beneficiary_totals t where t.amount_minor<>0) a using(beneficiary_id)
   where p.amount_minor is distinct from a.amount_minor);
exception when others then return false;
end $$;
create function lts_recognition_delta.ownership_pointer_guard() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_recognition_delta as $$
begin
 if new.generation is not null and not ownership_published_matches(new.epoch,new.generation,new.scope_digest,new.authority_digest)
  then raise exception 'ownership publication state differs from approved cut';end if;
 return new;
end $$;
create trigger ownership_exact_pointer before update on lts_recognition_delta.pointer
 for each row execute function lts_recognition_delta.ownership_pointer_guard();

-- Preserve 034's scope, floor, expiry and atomic membership conditions and add
-- exact ownership-state validation. All existing visible_cut consumers, including
-- legacy shadow leaderboard/profile, now fail closed on a stale ownership pin.
create or replace function lts_recognition_delta.visible_cut(expected_scope text, minimum_epoch bigint)
returns lts_recognition_delta.pointer language sql stable security definer set search_path=pg_catalog,lts_recognition_delta as $$
 select p from pointer p where p.singleton and p.scope_digest=expected_scope and minimum_epoch>=1 and p.epoch>=minimum_epoch
  and p.generation is not null and p.valid_until>statement_timestamp() and atomic_membership_available()
  and ownership_published_matches(p.epoch,p.generation,p.scope_digest,p.authority_digest)
$$;

-- 036's indexed native reader is reused after the whole-state approval, rather
-- than falling through to a family-specific validator that expects old owners.
-- The exact staged payload includes the original and corrected decision history.
alter function lts_recognition_records.read_page(text,bigint,text,text,integer,text,text,bigint,bigint,text) rename to read_page_before_ownership_release;
revoke execute on function lts_recognition_records.read_page_before_ownership_release(text,bigint,text,text,integer,text,text,bigint,bigint,text) from lts_recognition_snapshot_reader;
create function lts_recognition_records.read_page(expected_scope text,minimum_epoch bigint,requested_view text,selector text,page_size integer,query_text text,requested_status text,cursor_epoch bigint,cursor_generation bigint,after_id text) returns jsonb
language plpgsql stable security definer set search_path=pg_catalog,lts_recognition_records as $$
#variable_conflict error
declare reply jsonb; approved lts_recognition_delta.ownership_release_pin;
begin
 reply:=read_page_before_ownership_release(expected_scope,minimum_epoch,requested_view,selector,page_size,query_text,requested_status,cursor_epoch,cursor_generation,after_id);
 if reply->>'status' is distinct from 'available' then return reply;end if;
 select * into approved from lts_recognition_delta.ownership_release_pin p where p.singleton and p.scope_digest=expected_scope and p.epoch=(reply->>'epoch')::bigint;
 if not found then return '{"status":"unavailable"}';end if;
 return reply||jsonb_build_object('mathematicalPolicies',approved.mathematical_policies,'expansionPolicies',approved.expansion_policies,'marginalPolicies',approved.marginal_policies);
end $$;
revoke all on function lts_recognition_delta.ownership_release_state(text),lts_recognition_delta.pin_ownership_release(text,text,text,bigint,text,text,text,text),
 lts_recognition_delta.ownership_receipt_guard(),lts_recognition_delta.ownership_published_matches(bigint,bigint,text,text),lts_recognition_delta.ownership_pointer_guard(),
 lts_recognition_delta.visible_cut(text,bigint),lts_recognition_records.read_page(text,bigint,text,text,integer,text,text,bigint,bigint,text) from public;
grant execute on function lts_recognition_records.read_page(text,bigint,text,text,integer,text,text,bigint,bigint,text) to lts_recognition_snapshot_reader;
commit;
