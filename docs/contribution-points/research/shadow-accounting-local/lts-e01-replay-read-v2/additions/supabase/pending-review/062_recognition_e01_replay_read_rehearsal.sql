-- One posted E01 scope, owner-only private read rehearsal after 061.
-- No publication, no writer changes and no access grants. The independently
-- retained 057 opening snapshot is evidence, not a source of new authority.
begin;
select lts_automated_points.require_shadow();
select lts_automated_points.expansion_assert(not exists(select from lts_recognition_delta.cuts)
  and (select withdrawn from lts_recognition_projection.publication where singleton), 'E01 read requires fenced publication');

create function lts_automated_points.e01_replay_read_value(p_facts jsonb,p_digest text) returns jsonb
language sql immutable strict set search_path=pg_catalog as $$
 select jsonb_build_object('amountMinor',p_facts->'amountMinor','band',p_facts->'band',
   'policyRevision',p_facts->'policyRevision','policyDigest',p_facts->'policyDigest',
   'evidenceDigest',p_facts->'evidenceDigest','resultDigest',p_digest,'ruleId',p_facts->'ruleId',
   'allocations',coalesce((select jsonb_agg(jsonb_build_object('beneficiaryId',j.a->>'beneficiaryId','minor',j.a->'minor') order by j.ord)
                 from jsonb_array_elements(p_facts->'allocations') with ordinality j(a,ord)),'[]'::jsonb))
$$;

create function lts_automated_points.e01_replay_read_rehearsal(p_cut text,p_checkpoint text,p_opening text) returns jsonb
language plpgsql stable security invoker set search_path=pg_catalog,lts_automated_points set timezone='UTC' as $$
#variable_conflict error
declare
 admission_row e01_replay_admissions; permit_row e01_replay_permits; receipt_row e01_replay_receipts;
 item_row e01_replay_items; movement_row movements; valuation_row valuations; authorization_row authorizations;
 out_row lts_recognition_projection.outbox; marginal_row marginal_cuts;
 packet_doc jsonb; plan_doc jsonb; opening_doc jsonb; original_record jsonb; record_doc jsonb; v_scope_item_doc jsonb;
 history_doc jsonb; history_item jsonb; view_doc jsonb; expected_payload jsonb; scope_doc jsonb;
 all_records jsonb:='{}'::jsonb; records_doc jsonb; used_movements text[]:=array[]::text[];
 previous_key text; wanted_movement text; value_key text; authorization_key text; accounting_key text;
 previous_sequence bigint; opening_max bigint:=0; movement_count integer:=0; expected_changes integer:=0;
 item_count integer:=0; target_key text; balances_doc jsonb; projection_doc jsonb; total_minor numeric;
 has_record boolean; changed boolean;
begin
 perform require_shadow();
 -- STABLE, invoker-only reader: one statement snapshot, no locks that modify
 -- custody and no certificate issuance. All public and rotation fences stay on.
 perform expansion_assert(expansion_digest(p_cut) and expansion_digest(p_checkpoint),'E01 read invalid checkpoint');
 perform expansion_assert(exists(select from unified_state s join unified_cuts c on c.digest=s.active_cut
  join expansion_state x on x.active_cut=c.expansion_cut join overlap_priority_cuts p on p.unified_cut=c.digest
  cross join lts_recognition_shadow_control.scope control
  where s.singleton and s.active_cut=p_cut and x.fenced and control.singleton and not control.paused)
  and not exists(select from strict_restore where quarantine_epoch is not null)
  and legacy_bridge_valid(),'E01 read unavailable custody');
 perform expansion_assert(strict_journal_digest()->>'journalDigest'=p_checkpoint,'E01 read stale checkpoint');
 perform expansion_assert(not exists(select from lts_recognition_delta.cuts)
  and (select withdrawn from lts_recognition_projection.publication where singleton),'E01 read requires fenced publication');
 perform expansion_assert((select count(*) from e01_replay_admissions)=1 and (select count(*) from e01_replay_receipts)=1
  and not exists(select from e01_replay_context) and not exists(select from expansion_revisions)
  and (select count(*) from movements) between 1 and 4096
  and lts_recognition_delta.atomic_membership_available() and lts_recognition_delta.exact_coverage()
  and not exists(select from lts_recognition_projection.outbox where projected_at is null),'E01 read incomplete or unsupported journal');
 select * into strict admission_row from e01_replay_admissions;
 select * into strict receipt_row from e01_replay_receipts;
 select * into strict permit_row from e01_replay_permits x where x.id=receipt_row.permit_id;
 select * into strict marginal_row from marginal_cuts x where x.digest=admission_row.marginal_cut;
 packet_doc:=admission_row.wire::jsonb;plan_doc:=packet_doc->'plan';
 target_key:=marginal_row.wire::jsonb->'frontier'->'body'->>'targetId';
 perform expansion_assert(math_hash(admission_row.wire)=admission_row.digest and expansion_canonical(packet_doc)=admission_row.wire
  and math_hash(marginal_row.wire)=marginal_row.digest and expansion_hash(plan_doc)=admission_row.plan_digest
  and packet_doc->>'planDigest'=admission_row.plan_digest and packet_doc->'earned'='false'::jsonb
  and packet_doc->'postingAuthorized'='false'::jsonb and plan_doc->'earned'='false'::jsonb and plan_doc->'postingAuthorized'='false'::jsonb
  and (admission_row.active_cut,admission_row.marginal_cut,admission_row.scope_digest,admission_row.opening_checkpoint)
      =(p_cut,plan_doc->>'marginalCutDigest',plan_doc->>'scopeDigest',plan_doc->>'journalDigest')
  and plan_doc->>'activeCut'=p_cut and receipt_row.admission_digest=admission_row.digest
  and (permit_row.admission_digest,permit_row.plan_digest)=(admission_row.digest,admission_row.plan_digest)
  and not exists(select from e01_replay_revocations x where x.permit_id=permit_row.id)
  and target_key ~ '^[A-Za-z0-9_][A-Za-z0-9_.:''-]{0,159}$','E01 read replay binding differs');
 -- The opening is exactly the 057 snapshot already committed by 060/061.
 -- It is not possible to supply a new opening with modified history/balances
 -- without breaking the retained admission's digest. Reject noncanonical JSON.
 perform expansion_assert(p_opening is not null and octet_length(p_opening) between 1 and 2097152
  and math_hash(p_opening)=plan_doc->>'snapshotDigest'
  and math_hash(p_opening)=packet_doc->'custody'->'body'->>'snapshotDigest','E01 read opening snapshot differs');
 opening_doc:=p_opening::jsonb;
 perform expansion_assert(expansion_canonical(opening_doc)=p_opening and opening_doc->>'schema'='lts.recognition.ownership-read-rehearsal.v1'
  and opening_doc->>'activeCut'=p_cut and opening_doc->>'journalDigest'=admission_row.opening_checkpoint
  and opening_doc->'totalMinor'=plan_doc->'globalBeforeMinor' and opening_doc->'earned'='false'::jsonb
  and opening_doc->'publicationAuthorized'='false'::jsonb and jsonb_typeof(opening_doc->'records')='array'
  and jsonb_array_length(opening_doc->'records') between 1 and 256,'E01 read opening snapshot differs');
 -- Rebind every historical opening movement to the retained journal and
 -- exact raw valuation bytes. 057 already qualified semantic/owner custody
 -- for this precise opening, 061 authenticated it again before posting.
 for original_record in select j.r from jsonb_array_elements(opening_doc->'records') j(r) loop
  perform expansion_assert(original_record->>'workId' is not null and not (all_records ? (original_record->>'workId'))
    and original_record->'earned'='false'::jsonb and jsonb_typeof(original_record->'history')='array'
    and jsonb_array_length(original_record->'history') between 1 and 2,'E01 read opening history differs');
  previous_key:=null;previous_sequence:=0;view_doc:=null;
  for history_item in select j.h from jsonb_array_elements(original_record->'history') j(h) loop
   select * into strict movement_row from movements x where x.digest=history_item->>'movementDigest';
   select * into strict valuation_row from valuations x where x.digest=movement_row.valuation_digest;
   select * into strict authorization_row from authorizations x where x.id=movement_row.authorization_id;
   select * into strict out_row from lts_recognition_projection.outbox x where (x.movement_sequence,x.movement_digest)=(movement_row.sequence,movement_row.digest);
   view_doc:=e01_replay_read_value(valuation_row.facts,valuation_row.digest);
   perform expansion_assert(not (movement_row.digest=any(used_movements)) and movement_row.sequence>previous_sequence
    and (movement_row.work_id,movement_row.purpose_id)=(original_record->>'workId',original_record->>'purposeId')
    and movement_row.previous_movement_digest is not distinct from previous_key
    and valuation_row.previous_movement_digest is not distinct from previous_key
    and authorization_row.previous_movement_digest is not distinct from previous_key
    and history_item->>'previousMovementDigest' is not distinct from previous_key
    and (valuation_row.work_id,valuation_row.purpose_id)=(movement_row.work_id,movement_row.purpose_id)
    and math_hash(valuation_row.payload)=valuation_row.digest and valuation_row.facts=valuation_row.payload::jsonb
    and valuation_row.facts->>'workId'=movement_row.work_id and valuation_row.facts->>'purposeId'=movement_row.purpose_id
    and authorization_row.valuation_digest=valuation_row.digest and authorization_row.coverage='complete' and authorization_row.overlap='clear'
    and authorization_row.expires_at>out_row.recorded_at and out_row.projected_at is not null
    and math_hash(jsonb_build_array('automated-shadow-v1',authorization_row.id,valuation_row.digest,previous_key)::text)=movement_row.digest
    and view_doc=history_item->'valuation' and (view_doc->>'amountMinor')::numeric>0,'E01 read opening movement differs');
   previous_key:=movement_row.digest;previous_sequence:=movement_row.sequence;opening_max:=greatest(opening_max,previous_sequence);
   used_movements:=array_append(used_movements,movement_row.digest);
  end loop;
  perform expansion_assert(view_doc=original_record->'current','E01 read opening head differs');
  all_records:=all_records||jsonb_build_object(original_record->>'workId',original_record);
 end loop;
 perform expansion_assert(jsonb_typeof(plan_doc->'rows')='array' and jsonb_array_length(plan_doc->'rows') between 1 and 128
  and (select count(*) from e01_replay_items)=jsonb_array_length(plan_doc->'rows')
  and (select count(*) from marginal_entries)=(select count(*) from jsonb_array_elements(plan_doc->'rows') j(r) where (j.r->>'beforeMinor')::numeric>0),'E01 read scope census differs');
 -- Replay the committed scope map, never create a new valuation or infer
 -- ownership from historical allocations. Retain all original history.
 previous_sequence:=opening_max;
 for v_scope_item_doc in select j.r from jsonb_array_elements(plan_doc->'rows') j(r) loop
  item_count:=item_count+1;
  select * into strict item_row from e01_replay_items x where x.work_id=v_scope_item_doc->>'workId';
  perform expansion_assert(item_row.admission_digest=admission_row.digest and item_row.ordinal=item_count and item_row.row_doc=v_scope_item_doc
   and item_row.effective_unit is not distinct from v_scope_item_doc->>'afterUnit'
   and v_scope_item_doc->>'action' in ('open','revise','reverse','retain','zero')
   and ((v_scope_item_doc->>'afterMinor')::numeric=0)=(item_row.effective_unit is null),'E01 read scope item differs');
  original_record:=all_records->(item_row.work_id);has_record:=original_record is not null;
  perform expansion_assert(has_record=((v_scope_item_doc->>'beforeMinor')::numeric>0),'E01 read opening scope differs');
  if has_record then
   perform expansion_assert(original_record->>'purposeId'='e01:marginal-shortening-shadow'
    and original_record->>'effectDigest'=v_scope_item_doc->>'effectDigest' and original_record->>'sourceDigest'=v_scope_item_doc->>'sourceDigest'
    and original_record->>'targetId'=target_key and original_record->'current'->'amountMinor'=v_scope_item_doc->'beforeMinor'
    and original_record->'current'->>'resultDigest'=v_scope_item_doc->>'headValuation'
    and original_record->'history'->0->>'movementDigest'=v_scope_item_doc->>'originalMovement'
    and original_record->'history'->(jsonb_array_length(original_record->'history')-1)->>'movementDigest'=v_scope_item_doc->>'headMovement'
    and original_record->'current'->'allocations'=coalesce((select jsonb_agg(jsonb_build_object('beneficiaryId',j.a->>'beneficiaryId','minor',j.a->'minor') order by j.ord)
      from jsonb_array_elements(v_scope_item_doc->'beforeAllocations') with ordinality j(a,ord)),'[]'::jsonb),'E01 read opening scope differs');
  end if;
  changed:=v_scope_item_doc->>'action' in ('open','revise','reverse');
  if not changed then
   perform expansion_assert(item_row.valuation_digest is null and item_row.movement_digest is null
    and v_scope_item_doc->'beforeMinor'=v_scope_item_doc->'afterMinor' and v_scope_item_doc->'beforeAllocations'=v_scope_item_doc->'afterAllocations'
    and v_scope_item_doc->>'beforeUnit' is not distinct from v_scope_item_doc->>'afterUnit','E01 read unchanged item differs');
   continue;
  end if;
  expected_changes:=expected_changes+1;expected_payload:=e01_replay_payload(plan_doc,v_scope_item_doc);
  value_key:=expansion_hash(expected_payload);authorization_key:='e01-replay:'||value_key;
  accounting_key:=expansion_hash(jsonb_build_array('lts.e01.replay-accounting.v1',admission_row.digest,permit_row.id,value_key));
  wanted_movement:=math_hash(jsonb_build_array('automated-shadow-v1',authorization_key,value_key,v_scope_item_doc->>'headMovement')::text);
  perform expansion_assert((item_row.valuation_digest,item_row.payload,item_row.authorization_id,item_row.accounting_digest,item_row.movement_digest)
    =(value_key,expansion_canonical(expected_payload),authorization_key,accounting_key,wanted_movement),'E01 read replay item bytes differ');
  select * into strict movement_row from movements x where x.digest=wanted_movement;
  select * into strict valuation_row from valuations x where x.digest=value_key;
  select * into strict authorization_row from authorizations x where x.id=authorization_key;
  select * into strict out_row from lts_recognition_projection.outbox x where (x.movement_sequence,x.movement_digest)=(movement_row.sequence,movement_row.digest);
  perform expansion_assert(not (wanted_movement=any(used_movements)) and movement_row.sequence>previous_sequence
    and (movement_row.work_id,movement_row.purpose_id,movement_row.valuation_digest,movement_row.authorization_id)
       =(item_row.work_id,'e01:marginal-shortening-shadow',value_key,authorization_key)
    and movement_row.previous_movement_digest is not distinct from v_scope_item_doc->>'headMovement'
    and valuation_row.previous_movement_digest is not distinct from v_scope_item_doc->>'headMovement'
    and authorization_row.previous_movement_digest is not distinct from v_scope_item_doc->>'headMovement'
    and (valuation_row.work_id,valuation_row.purpose_id)=(movement_row.work_id,movement_row.purpose_id)
    and valuation_row.payload=item_row.payload and valuation_row.facts=expected_payload and math_hash(valuation_row.payload)=value_key
    and (authorization_row.valuation_digest,authorization_row.evidence_digest,authorization_row.coverage,authorization_row.overlap,authorization_row.expires_at)
       =(value_key,accounting_key,'complete','clear',permit_row.expires_at)
    and authorization_row.expires_at>out_row.recorded_at and out_row.projected_at is not null,'E01 read posted movement differs');
  previous_sequence:=movement_row.sequence;used_movements:=array_append(used_movements,wanted_movement);
  view_doc:=e01_replay_read_value(valuation_row.facts,value_key);
  perform expansion_assert(view_doc->'amountMinor'=v_scope_item_doc->'afterMinor'
   and view_doc->'allocations'=coalesce((select jsonb_agg(jsonb_build_object('beneficiaryId',j.a->>'beneficiaryId','minor',j.a->'minor') order by j.ord)
     from jsonb_array_elements(v_scope_item_doc->'afterAllocations') with ordinality j(a,ord)),'[]'::jsonb),'E01 read current allocation differs');
  history_doc:=coalesce(original_record->'history','[]'::jsonb)||jsonb_build_array(jsonb_build_object('movementDigest',wanted_movement,
   'previousMovementDigest',v_scope_item_doc->'headMovement','revisionDigest',admission_row.digest,'valuation',view_doc));
  if has_record then
   record_doc:=original_record||jsonb_build_object('status',case when v_scope_item_doc->>'action'='reverse' then 'reversed' else 'corrected' end,'current',view_doc,'history',history_doc);
  else
   perform expansion_assert(v_scope_item_doc->>'action'='open' and (v_scope_item_doc->>'afterMinor')::numeric>0,'E01 read invalid new root');
   record_doc:=jsonb_build_object('workId',item_row.work_id,'purposeId','e01:marginal-shortening-shadow','targetId',target_key,
    'sourceCutDigest',admission_row.marginal_cut,'effectDigest',v_scope_item_doc->>'effectDigest','sourceDigest',v_scope_item_doc->>'sourceDigest',
    'capturedAt',to_char(out_row.recorded_at at time zone 'UTC','YYYY-MM-DD"T"HH24:MI:SS"Z"'),
    'status','recognized','current',view_doc,'history',history_doc,'earned',false);
  end if;
  all_records:=all_records||jsonb_build_object(item_row.work_id,record_doc);
 end loop;
 movement_count:=cardinality(used_movements);
 perform expansion_assert(movement_count=(select count(*) from movements) and movement_count=(select count(*) from lts_recognition_projection.outbox)
   and not exists(select from movements x where not (x.digest=any(used_movements)))
   and (select count(*) from jsonb_object_keys(all_records))=jsonb_array_length(opening_doc->'records')+(plan_doc->>'newlyPositive')::integer,
   'E01 read movement census differs');
 select jsonb_agg(j.value order by j.key collate "C") into records_doc from jsonb_each(all_records) j;
 -- Verify current credit, complete movement activity, and projection totals.
 select coalesce(jsonb_object_agg(q.actor,q.minor),'{}'::jsonb) into balances_doc from (
  select j.a->>'beneficiaryId' actor,sum((j.a->>'minor')::numeric) minor from jsonb_array_elements(records_doc) z(r)
   cross join lateral jsonb_array_elements(z.r->'current'->'allocations') j(a) group by j.a->>'beneficiaryId') q;
 select coalesce(sum((j.r->'current'->>'amountMinor')::numeric),0) into total_minor from jsonb_array_elements(records_doc) j(r);
 select coalesce(jsonb_object_agg(x.beneficiary_id,x.amount_minor),'{}'::jsonb) into projection_doc from lts_recognition_projection.beneficiary_totals x where x.amount_minor<>0;
 perform expansion_assert(balances_doc=plan_doc->'proposedBalances' and balances_doc=projection_doc
  and total_minor=(plan_doc->>'globalAfterMinor')::numeric and total_minor=coalesce((select sum(j.value::numeric) from jsonb_each_text(balances_doc) j),0)
  and not exists(select from jsonb_array_elements(records_doc) z(r) where (z.r->'current'->>'amountMinor')::numeric is distinct from
    coalesce((select sum((j.a->>'minor')::numeric) from jsonb_array_elements(z.r->'current'->'allocations') j(a)),0)
    or exists(select from jsonb_array_elements(z.r->'current'->'allocations') j(a) where (j.a->>'minor')::numeric<=0))
  and not exists(select from lts_recognition_projection.beneficiary_totals x where x.amount_minor<0)
  and not exists(select from (
   select journal_movement.sequence movement_sequence,journal_delta.beneficiary_id,sum(journal_delta.delta_minor::numeric) delta_minor
   from movements journal_movement join movement_deltas journal_delta on journal_delta.movement_digest=journal_movement.digest
   group by journal_movement.sequence,journal_delta.beneficiary_id having sum(journal_delta.delta_minor::numeric)<>0
  ) x full join lts_recognition_projection.beneficiary_activity y using(movement_sequence,beneficiary_id)
  where x.delta_minor is distinct from y.delta_minor),'E01 read projection differs');
 perform expansion_assert(receipt_row.receipt=jsonb_build_object('status','hypothetical_batch_recorded','admissionDigest',admission_row.digest,
  'planDigest',admission_row.plan_digest,'permitId',permit_row.id,'movementCount',expected_changes,'globalMinor',total_minor,
  'balances',balances_doc,'earned',false,'publicationAuthorized',false),'E01 read receipt differs');
 scope_doc:=jsonb_build_object('admissionDigest',admission_row.digest,'planDigest',admission_row.plan_digest,'permitId',permit_row.id,
  'scopeDigest',admission_row.scope_digest,'marginalCutDigest',admission_row.marginal_cut,'reviewDigest',plan_doc->>'reviewDigest','rows',plan_doc->'rows');
 return jsonb_build_object('schema','lts.recognition.e01-replay-read-rehearsal.v1','activeCut',p_cut,'journalDigest',p_checkpoint,
   'records',records_doc,'replay',scope_doc,'balances',balances_doc,'totalMinor',total_minor,'earned',false,'publicationAuthorized',false);
end $$;
revoke all on function lts_automated_points.e01_replay_read_value(jsonb,text),lts_automated_points.e01_replay_read_rehearsal(text,text,text) from public;
commit;
