-- One exact, disposable replay batch after 060. No public certificate or cut
-- rotation. The existing valuations, authorizations, movements and projector
-- remain the only accounting journal. External synthetic review is not proof
-- of real invalidation or production authority.
begin;
select lts_automated_points.require_shadow();
select lts_automated_points.expansion_assert(not exists(select from lts_recognition_delta.cuts)
  and (select withdrawn from lts_recognition_projection.publication where singleton), 'E01 atomic replay requires fenced publication');
create table lts_automated_points.e01_replay_permits (
 id text primary key, sequence bigint generated always as identity unique,
 admission_digest text not null references lts_automated_points.e01_replay_admissions(digest),
 plan_digest text not null, expires_at timestamptz not null
);
create table lts_automated_points.e01_replay_revocations (
 permit_id text primary key references lts_automated_points.e01_replay_permits(id), evidence_digest text not null
);
-- Complete scope membership, including unchanged and zero rows. The new
-- effective interval map supersedes (never deletes) historical reservations.
create table lts_automated_points.e01_replay_items (
 admission_digest text not null references lts_automated_points.e01_replay_admissions(digest),
 work_id text primary key, ordinal integer not null unique, row_doc jsonb not null,
 effective_unit text unique, valuation_digest text unique, payload text,
 authorization_id text unique, accounting_digest text unique,
 movement_digest text unique,
 check ((valuation_digest is null and payload is null and authorization_id is null and accounting_digest is null and movement_digest is null)
   or (valuation_digest is not null and payload is not null and authorization_id is not null and accounting_digest is not null and movement_digest is not null))
);
create table lts_automated_points.e01_replay_receipts (
 admission_digest text primary key references lts_automated_points.e01_replay_admissions(digest),
 permit_id text not null unique references lts_automated_points.e01_replay_permits(id), receipt jsonb not null
);
-- Only the batch SECURITY DEFINER can create this transient exact transaction
-- binding. No role grants, user-controlled GUC, or persistent open bypass.
create table lts_automated_points.e01_replay_context (
 singleton boolean primary key check(singleton), admission_digest text not null,
 permit_id text not null, backend_pid integer not null, transaction_id bigint not null
);
revoke all on lts_automated_points.e01_replay_permits,lts_automated_points.e01_replay_revocations,
 lts_automated_points.e01_replay_items,lts_automated_points.e01_replay_receipts,lts_automated_points.e01_replay_context from public;
create trigger e01_permits_immutable before update or delete or truncate on lts_automated_points.e01_replay_permits for each statement execute function lts_automated_points.keep_e01_replay_admission();
create trigger e01_revocations_immutable before update or delete or truncate on lts_automated_points.e01_replay_revocations for each statement execute function lts_automated_points.keep_e01_replay_admission();
create trigger e01_items_immutable before update or delete or truncate on lts_automated_points.e01_replay_items for each statement execute function lts_automated_points.keep_e01_replay_admission();
create trigger e01_receipts_immutable before update or delete or truncate on lts_automated_points.e01_replay_receipts for each statement execute function lts_automated_points.keep_e01_replay_admission();

create function lts_automated_points.approve_e01_replay(p_id text,p_admission text,p_plan text,p_expiry timestamptz) returns boolean
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
#variable_conflict error
declare saved e01_replay_permits;
begin
 perform require_shadow();perform pg_advisory_xact_lock(270321,1);perform require_revision_custody();
 perform expansion_assert(valid_id(p_id) and expansion_digest(p_admission) and expansion_digest(p_plan) and p_expiry is not null and isfinite(p_expiry), 'E01 invalid batch permit');
 select * into saved from e01_replay_permits x where x.id=p_id;
 if found then
  perform expansion_assert((saved.admission_digest,saved.plan_digest,saved.expires_at)=(p_admission,p_plan,p_expiry),'E01 conflicting batch permit');return false;
 end if;
 perform expansion_assert(not exists(select from e01_replay_receipts) and exists(select from e01_replay_admissions x
   where x.digest=p_admission and x.plan_digest=p_plan and x.opening_checkpoint=strict_journal_digest_before_e01_replay()->>'journalDigest') and (select count(*) from e01_replay_permits)<4096, 'E01 unavailable or stale batch admission');
 insert into e01_replay_permits(id,admission_digest,plan_digest,expires_at) values(p_id,p_admission,p_plan,p_expiry);return true;
end $$;
create function lts_automated_points.revoke_e01_replay(p_id text,p_evidence text) returns boolean
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
#variable_conflict error
begin
 perform require_shadow();perform pg_advisory_xact_lock(270321,1);
 perform expansion_assert(expansion_digest(p_evidence) and exists(select from e01_replay_permits p where p.id=p_id)
   and not exists(select from e01_replay_receipts r where r.permit_id=p_id),'E01 batch revocation unavailable');
 insert into e01_replay_revocations values(p_id,p_evidence) on conflict do nothing;
 if found then return true;end if;
 perform expansion_assert(exists(select from e01_replay_revocations r where r.permit_id=p_id and r.evidence_digest=p_evidence),'E01 conflicting batch revocation');return false;
end $$;

create function lts_automated_points.e01_replay_payload(p_plan jsonb,p_row jsonb) returns jsonb
language sql immutable set search_path=pg_catalog,lts_automated_points as $$
 select jsonb_build_object('policyId','lts-e01-marginal-shadow','policyRevision','fixture-e01-marginal-v1',
 'policyDigest',p_plan->>'policyDigest','ruleId','e01-marginal-cumulative-v1','workId',p_row->>'workId',
 'purposeId','e01:marginal-shortening-shadow','band','marginal','amountMinor',p_row->'afterMinor',
 'evidenceDigest',expansion_hash(jsonb_build_array('lts.e01.replay-evidence.v1',expansion_hash(p_plan),p_row->>'effectDigest',p_row->'headMovement',p_plan->>'reviewDigest')),
 'achievementDigest',p_row->>'effectDigest','newUnits',case when p_row->>'afterUnit' is null then '[]'::jsonb else jsonb_build_array(p_row->>'afterUnit') end,
 'allocations',p_row->'afterAllocations')
$$;

-- Every exceptional dispatch checks a private transaction binding and the
-- exact permit. This remains unavailable to individual scorer/runner calls.
create function lts_automated_points.require_e01_replay_item(p_value text) returns lts_automated_points.e01_replay_items
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
#variable_conflict error
declare item e01_replay_items;
begin
 perform require_shadow();
 select i.* into item from e01_replay_items i join e01_replay_context c using(admission_digest)
 join e01_replay_permits p on p.id=c.permit_id
 where i.valuation_digest=p_value and c.singleton and c.backend_pid=pg_backend_pid() and c.transaction_id=txid_current()
   and p.admission_digest=i.admission_digest and p.expires_at>clock_timestamp()
   and p.id=(select x.id from e01_replay_permits x order by x.sequence desc limit 1)
   and not exists(select from e01_replay_revocations r where r.permit_id=p.id)
   and not exists(select from e01_replay_receipts r where r.admission_digest=i.admission_digest);
 perform expansion_assert(found,'E01 replay requires exact atomic batch context');
 perform require_revision_custody();return item;
end $$;
create function lts_automated_points.require_e01_replay_binding(p_value text,p_account text,p_parent text) returns void
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
#variable_conflict error
declare item e01_replay_items;
begin
 item:=require_e01_replay_item(p_value);
 perform expansion_assert(item.accounting_digest=p_account and item.row_doc->>'headMovement' is not distinct from p_parent
   and exists(select from valuations v where v.digest=p_value and v.work_id=item.work_id and v.purpose_id='e01:marginal-shortening-shadow'
     and v.payload=item.payload and v.facts=item.payload::jsonb and v.previous_movement_digest is not distinct from p_parent), 'E01 replay exact valuation binding differs');
end $$;
create function lts_automated_points.check_e01_replay_movement(p_result text,p_auth text,p_parent text,p_work text,p_purpose text,p_movement text) returns void
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
#variable_conflict error
declare item e01_replay_items; a authorizations; change_row jsonb; actor_key text; balance numeric; positive_history numeric; delta_value numeric;
begin
 item:=require_e01_replay_item(p_result);select * into strict a from authorizations x where x.id=p_auth;
 perform require_e01_replay_binding(p_result,a.evidence_digest,p_parent);
 perform expansion_assert(item.work_id=p_work and p_purpose='e01:marginal-shortening-shadow' and item.authorization_id=p_auth
  and item.movement_digest=p_movement and a.valuation_digest=p_result and a.previous_movement_digest is not distinct from p_parent
  and a.coverage='complete' and a.overlap='clear' and a.expires_at>clock_timestamp()
  and a.id=(select x.id from authorizations x where x.valuation_digest=p_result order by x.sequence desc limit 1)
  and not exists(select from lts_recognition_shadow_control.revoked_authorizations r where r.authorization_id=a.id)
  and (select m.digest from movements m where m.work_id=p_work and m.purpose_id=p_purpose order by m.sequence desc limit 1) is not distinct from p_parent,
  'E01 replay movement binding differs');
 for change_row in select j.r from jsonb_array_elements(item.row_doc->'deltas') j(r) loop
  actor_key:=change_row->>'beneficiaryId';delta_value:=(change_row->>'minorDelta')::numeric;
  select coalesce(sum(d.delta_minor::numeric),0),coalesce(sum(greatest(d.delta_minor,0)::numeric),0) into balance,positive_history from movement_deltas d where d.beneficiary_id=actor_key;
  perform expansion_assert(balance+delta_value between 0 and 9223372036854775807 and positive_history+greatest(delta_value,0)<=9223372036854775807,'E01 replay integer range exceeded');
 end loop;
end $$;

-- Explicit exact dispatch in the already qualified trigger chain. Retain all
-- non-replay branches. No triggers are disabled. The ordinary movement API
-- still enforces the generic pair, predecessor, clearance and legacy checks.
do $patch$
declare entry record; definition text; anchor text:=E'\nbegin\n'; sig regprocedure;
begin
 for entry in select * from (values
 ('check_unified_valuation()', $h$ if exists(select from e01_replay_items i where i.valuation_digest=new.digest) then perform require_e01_replay_item(new.digest);perform expansion_assert(exists(select from e01_replay_items i where i.valuation_digest=new.digest and i.work_id=new.work_id and new.purpose_id='e01:marginal-shortening-shadow' and i.payload=new.payload and new.facts=new.payload::jsonb and i.row_doc->>'headMovement' is not distinct from new.previous_movement_digest),'E01 replay valuation differs');return new;end if;perform expansion_assert(not exists(select from e01_replay_receipts),'E01 further journal writing not qualified');$h$),
 ('require_semantic_binding(text,text)', $h$ if exists(select from e01_replay_items i where i.valuation_digest=result_digest) then perform require_e01_replay_binding(result_digest,accounting_fact,(select v.previous_movement_digest from valuations v where v.digest=result_digest));return;end if;$h$),
 ('pin_expansion_authorization()', $h$ if exists(select from e01_replay_items i where i.valuation_digest=new.valuation_digest) then perform require_e01_replay_binding(new.valuation_digest,new.evidence_digest,new.previous_movement_digest);return new;end if;$h$),
 ('pin_unified_authorization()', $h$ if exists(select from e01_replay_items i where i.valuation_digest=new.valuation_digest) then perform require_e01_replay_binding(new.valuation_digest,new.evidence_digest,new.previous_movement_digest);perform expansion_assert(exists(select from e01_replay_items i join e01_replay_context c using(admission_digest) join e01_replay_permits p on p.id=c.permit_id where i.valuation_digest=new.valuation_digest and i.authorization_id=new.id and new.coverage='complete' and new.overlap='clear' and new.expires_at=p.expires_at),'E01 replay authorization differs');return new;end if;perform expansion_assert(not exists(select from e01_replay_receipts),'E01 further journal writing not qualified');$h$),
 ('expansion_fence_incumbent()', $h$ if tg_table_schema='lts_automated_points' and tg_table_name='movements' then if exists(select from e01_replay_items i where i.valuation_digest=new.valuation_digest) then perform check_e01_replay_movement(new.valuation_digest,new.authorization_id,new.previous_movement_digest,new.work_id,new.purpose_id,new.digest);return new;end if;end if;$h$),
 ('check_unified_movement()', $h$ if exists(select from e01_replay_items i where i.valuation_digest=new.valuation_digest) then perform check_e01_replay_movement(new.valuation_digest,new.authorization_id,new.previous_movement_digest,new.work_id,new.purpose_id,new.digest);return new;end if;perform expansion_assert(not exists(select from e01_replay_receipts),'E01 further journal writing not qualified');$h$)
 ) t(signature,code) loop
  sig:=to_regprocedure('lts_automated_points.'||entry.signature);perform lts_automated_points.expansion_assert(sig is not null,'E01 missing dispatch function: '||entry.signature);
  definition:=pg_get_functiondef(sig);
  perform lts_automated_points.expansion_assert((length(definition)-length(replace(definition,anchor,'')))/length(anchor)=1,'E01 changed dispatch anchor: '||entry.signature);
  execute replace(definition,anchor,anchor||entry.code||E'\n');
 end loop;
end $patch$;

-- Preserve 060's opening pin. Bind all durable posting metadata to restore
-- checkpoints; projection timestamps remain excluded by the existing journal.
alter function lts_automated_points.strict_journal_digest() rename to strict_journal_digest_before_e01_posting;
create function lts_automated_points.strict_journal_digest() returns jsonb
language plpgsql stable security definer set search_path=pg_catalog,lts_automated_points set timezone='UTC' as $$
#variable_conflict error
declare old_pin jsonb:=strict_journal_digest_before_e01_posting();source_table regclass;count_rows bigint;table_hash text;pins jsonb:='{}'::jsonb;
begin
 foreach source_table in array array['e01_replay_permits','e01_replay_revocations','e01_replay_items','e01_replay_receipts']::regclass[] loop
  execute format($q$select count(*),math_hash(coalesce(string_agg(h,'' order by h collate "C"),'')) from (select math_hash(to_jsonb(row_data)::text) h from %s row_data limit 4097) q$q$,source_table) into count_rows,table_hash;
  perform expansion_assert(count_rows<=4096,'E01 replay restore local bound');pins:=pins||jsonb_build_object(source_table::text,jsonb_build_array(count_rows,table_hash));
 end loop;
 return old_pin||jsonb_build_object('journalDigest',math_hash((old_pin->>'journalDigest')||':'||pins::text));
end $$;

create function lts_automated_points.apply_e01_replay(p_permit text) returns jsonb
language plpgsql security definer set search_path=pg_catalog,lts_automated_points set timezone='UTC' as $$
#variable_conflict error
declare permit e01_replay_permits; admission e01_replay_admissions; saved e01_replay_receipts; plan_doc jsonb; packet jsonb;
 row_doc jsonb; candidate jsonb; raw text; value_key text; auth_key text; account_key text; movement_key text; parent_key text;
 item e01_replay_items; answer jsonb; projected jsonb; receipt_doc jsonb; final_balances jsonb; journal_balances jsonb;
 expected_delta jsonb; actual_delta jsonb; expected_count integer:=0; initial_count bigint; posted_count integer:=0;
begin
 perform require_shadow();perform pg_advisory_xact_lock(270321,1);
 select * into permit from e01_replay_permits p where p.id=p_permit;
 perform expansion_assert(found,'E01 batch permit missing');
 select * into saved from e01_replay_receipts r where r.admission_digest=permit.admission_digest;
 if found then
  perform expansion_assert(saved.permit_id=p_permit,'E01 batch already posted by another permit');return saved.receipt||jsonb_build_object('status','exact_replay');
 end if;
 perform expansion_assert(permit.expires_at>clock_timestamp() and permit.id=(select p.id from e01_replay_permits p order by p.sequence desc limit 1)
  and not exists(select from e01_replay_revocations r where r.permit_id=p_permit),'E01 batch permit stale or revoked');
 select * into strict admission from e01_replay_admissions a where a.digest=permit.admission_digest;
 packet:=admission.wire::jsonb;plan_doc:=packet->'plan';
 perform expansion_assert(math_hash(admission.wire)=admission.digest and expansion_hash(plan_doc)=permit.plan_digest and permit.plan_digest=admission.plan_digest,'E01 batch plan bytes differ');
 -- Acquire candidate result locks before pair locks; use try locks to avoid
 -- waiting while holding a conflicting lock. All supported writers honor
 -- custody. Additional NOWAIT table locks are deliberate local-only bounds.
 for row_doc in select j.r from jsonb_array_elements(plan_doc->'rows') j(r) where j.r->>'action' in ('open','revise','reverse') order by j.r->>'workId' loop
  value_key:=expansion_hash(e01_replay_payload(plan_doc,row_doc));
  perform expansion_assert(pg_try_advisory_xact_lock(270304,hashtext(value_key)),'E01 replay busy result');
 end loop;
 for row_doc in select j.r from jsonb_array_elements(plan_doc->'rows') j(r) order by j.r->>'workId' loop
  perform expansion_assert(pg_try_advisory_xact_lock(270292,hashtext((row_doc->>'workId')||chr(31)||'e01:marginal-shortening-shadow')),'E01 replay busy pair');
 end loop;
 perform 1 from lts_recognition_shadow_control.scope where singleton for share nowait;
 perform expansion_assert(pg_try_advisory_xact_lock(270311,0),'E01 replay busy custody');perform require_revision_custody();
 perform expansion_assert(pg_try_advisory_xact_lock(270320,2) and pg_try_advisory_xact_lock(270306,1),'E01 replay busy journal or projector');
 lock table valuations,authorizations,movements,lts_recognition_shadow_control.revoked_authorizations,
   contribution_points_v1.pools,contribution_points_v1.events,lts_recognition_projection.outbox,
   lts_recognition_projection.beneficiary_activity,lts_recognition_projection.beneficiary_totals,
   lts_recognition_projection.projection_checkpoint in share row exclusive mode nowait;
 perform expansion_assert(permit.expires_at>clock_timestamp() and admission.opening_checkpoint=strict_journal_digest_before_e01_replay()->>'journalDigest', 'E01 replay stale opening checkpoint');
 perform expansion_assert(plan_doc=e01_replay_plan(packet->'custody',packet->'review') and not exists(select from e01_replay_items) and not exists(select from e01_replay_context), 'E01 replay live plan differs');
 select count(*) into initial_count from movements;
 perform expansion_assert(initial_count+jsonb_array_length(plan_doc->'rows')<=4096 and not exists(select from lts_recognition_projection.outbox where projected_at is null)
   and not exists(select from lts_recognition_delta.cuts) and (select withdrawn from lts_recognition_projection.publication where singleton),'E01 replay incomplete or unfenced opening');
 -- Persist the complete supersession map. The original reservations are not
 -- rewritten, including where an identical digest changes effective owner.
 for row_doc in select j.r from jsonb_array_elements(plan_doc->'rows') j(r) order by (j.r->>'ordinal')::integer loop
  -- The original exact replay plan covers unified reservations. Recheck the
  -- protected legacy inventory and retained expansion-prior aliases as well.
  perform expansion_assert(not exists(select from legacy_bridge_entries b where b.canonical_work=row_doc->>'workId' or b.achievement_digest=row_doc->>'effectDigest')
   and not exists(select from legacy_bridge_units b where b.unit_digest=row_doc->>'afterUnit')
   and not exists(select from expansion_prior_units u join expansion_prior x using(work_id) where u.unit_digest=row_doc->>'afterUnit'
      and not exists(select from jsonb_array_elements(row_doc->'overlappingOriginalReservations') j(r) where j.r->>'unitDigest'=u.unit_digest and j.r->>'effectDigest'=x.achievement_digest))
   and not exists(select from expansion_prior x where (x.work_id=row_doc->>'workId' or x.achievement_digest=row_doc->>'effectDigest') and row_doc->>'beforeUnit' is null), 'E01 replay conflicts with protected prior coverage');
  raw:=null;value_key:=null;auth_key:=null;account_key:=null;movement_key:=null;
  if row_doc->>'action' in ('open','revise','reverse') then
   candidate:=e01_replay_payload(plan_doc,row_doc);raw:=expansion_canonical(candidate);value_key:=math_hash(raw);
   parent_key:=row_doc->>'headMovement';auth_key:='e01-replay:'||value_key;
   account_key:=expansion_hash(jsonb_build_array('lts.e01.replay-accounting.v1',admission.digest,p_permit,value_key));
   movement_key:=math_hash(jsonb_build_array('automated-shadow-v1',auth_key,value_key,parent_key)::text);
   expected_count:=expected_count+1;
  end if;
  insert into e01_replay_items values(admission.digest,row_doc->>'workId',(row_doc->>'ordinal')::integer,row_doc,row_doc->>'afterUnit',value_key,raw,auth_key,account_key,movement_key);
 end loop;
 insert into e01_replay_context values(true,admission.digest,p_permit,pg_backend_pid(),txid_current());
 for item in select i.* from e01_replay_items i where i.valuation_digest is not null order by i.ordinal loop
  parent_key:=item.row_doc->>'headMovement';
  insert into valuations values(item.valuation_digest,item.payload,item.work_id,'e01:marginal-shortening-shadow',item.payload::jsonb,parent_key);
  answer:=authorize_shadow(item.authorization_id,item.valuation_digest,item.accounting_digest,'complete','clear',parent_key,permit.expires_at);
  perform expansion_assert(answer->>'status'='authorization_recorded' and answer->'earned'='false'::jsonb,'E01 batch authorization failed');
  answer:=apply_shadow(item.authorization_id);
  perform expansion_assert(answer->>'status'='hypothetical_recorded' and answer->>'movementDigest'=item.movement_digest and answer->'earned'='false'::jsonb,'E01 batch movement failed');
  select coalesce(jsonb_agg(jsonb_build_object('beneficiaryId',d.beneficiary_id,'entitlementId',d.entitlement_id,'minorDelta',d.delta_minor) order by d.beneficiary_id collate "C"),'[]'::jsonb) into actual_delta
    from movement_deltas d where d.movement_digest=item.movement_digest and d.delta_minor<>0;
  expected_delta:=item.row_doc->'deltas';perform expansion_assert(actual_delta=expected_delta,'E01 posted deltas differ');posted_count:=posted_count+1;
 end loop;
 perform expansion_assert(posted_count=expected_count and (select count(*) from movements)=initial_count+expected_count,'E01 batch movement census differs');
 -- Project the whole batch IN THE SAME transaction, never expose a prefix.
 projected:=lts_recognition_projection.apply_batch(500);
 perform expansion_assert(projected->>'status'='ok' and (projected->>'projected')::integer=expected_count and projected->'earned'='false'::jsonb
  and not exists(select from lts_recognition_projection.outbox where projected_at is null) and lts_recognition_delta.atomic_membership_available() and lts_recognition_delta.exact_coverage(), 'E01 batch projection incomplete');
 select coalesce(jsonb_object_agg(q.beneficiary_id,q.minor),'{}'::jsonb) into journal_balances from (select d.beneficiary_id,sum(d.delta_minor::numeric) minor from movement_deltas d group by d.beneficiary_id having sum(d.delta_minor::numeric)<>0) q;
 select coalesce(jsonb_object_agg(t.beneficiary_id,t.amount_minor),'{}'::jsonb) into final_balances from lts_recognition_projection.beneficiary_totals t where t.amount_minor<>0;
 perform expansion_assert(journal_balances=plan_doc->'proposedBalances' and final_balances=journal_balances and not exists(
  (select m.sequence,d.beneficiary_id,d.delta_minor from movements m join movement_deltas d on d.movement_digest=m.digest where d.delta_minor<>0
   except all select a.movement_sequence,a.beneficiary_id,a.delta_minor from lts_recognition_projection.beneficiary_activity a)
  union all
  (select a.movement_sequence,a.beneficiary_id,a.delta_minor from lts_recognition_projection.beneficiary_activity a
   except all select m.sequence,d.beneficiary_id,d.delta_minor from movements m join movement_deltas d on d.movement_digest=m.digest where d.delta_minor<>0)
 ), 'E01 final projection or balances differ');
 perform expansion_assert(permit.expires_at>clock_timestamp(),'E01 batch permit expired before completion');
 receipt_doc:=jsonb_build_object('status','hypothetical_batch_recorded','admissionDigest',admission.digest,'planDigest',permit.plan_digest,'permitId',p_permit,
   'movementCount',expected_count,'globalMinor',plan_doc->'globalAfterMinor','balances',final_balances,'earned',false,'publicationAuthorized',false);
 insert into e01_replay_receipts values(admission.digest,p_permit,receipt_doc);delete from e01_replay_context where singleton;
 return receipt_doc;
end $$;
revoke all on function lts_automated_points.approve_e01_replay(text,text,text,timestamptz),lts_automated_points.revoke_e01_replay(text,text),lts_automated_points.e01_replay_payload(jsonb,jsonb),lts_automated_points.require_e01_replay_item(text),lts_automated_points.require_e01_replay_binding(text,text,text),lts_automated_points.check_e01_replay_movement(text,text,text,text,text,text),lts_automated_points.strict_journal_digest(),lts_automated_points.apply_e01_replay(text) from public;
grant execute on function lts_automated_points.approve_e01_replay(text,text,text,timestamptz) to lts_automated_points_accounting;
grant execute on function lts_automated_points.revoke_e01_replay(text,text) to lts_recognition_shadow_custodian;
grant execute on function lts_automated_points.apply_e01_replay(text) to lts_automated_points_runner;
commit;
