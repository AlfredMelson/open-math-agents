-- Private disposable owner-only READ rehearsal. Does not install a native
-- endpoint, issue a certificate, grant access, or lift the 056 reader fence.
begin;
select lts_automated_points.require_shadow();
select lts_automated_points.expansion_assert(not exists(select from lts_recognition_delta.cuts)
  and (select withdrawn from lts_recognition_projection.publication where singleton), 'ownership read requires fenced publication');

create function lts_automated_points.ownership_read_value(p_facts jsonb,p_digest text) returns jsonb
language sql immutable strict set search_path=pg_catalog as $$
 select jsonb_build_object('amountMinor',p_facts->'amountMinor','band',p_facts->'band',
   'policyRevision',p_facts->'policyRevision','policyDigest',p_facts->'policyDigest',
   'evidenceDigest',p_facts->'evidenceDigest','resultDigest',p_digest,'ruleId',p_facts->'ruleId',
   'allocations',(select jsonb_agg(jsonb_build_object('beneficiaryId',j.a->>'beneficiaryId','minor',j.a->'minor') order by j.ord)
                 from jsonb_array_elements(p_facts->'allocations') with ordinality j(a,ord)))
$$;

create function lts_automated_points.ownership_read_rehearsal(p_cut text,p_checkpoint text) returns jsonb
language plpgsql stable security invoker set search_path=pg_catalog,lts_automated_points set timezone='UTC' as $$
#variable_conflict error
declare
 e unified_entries; orig unified_origins; m movements; n movements; v valuations; next_v valuations;
 a authorizations; next_a authorizations; r ownership_revisions; out_row lts_recognition_projection.outbox;
 base_value jsonb; current_value jsonb; history_doc jsonb; records_doc jsonb:='[]'::jsonb;
 old_actors jsonb; next_actors jsonb; expected_actors jsonb; h jsonb; review_body jsonb; plan jsonb;
 checkpoint_doc jsonb; balances_doc jsonb; projected_doc jsonb;
 record_count integer:=0; correction_count integer:=0; total numeric:=0;
 has_successor boolean; has_registry boolean;
begin
 perform require_shadow();
 perform expansion_assert(expansion_digest(p_cut) and expansion_digest(p_checkpoint), 'ownership read invalid checkpoint');
 -- A single STABLE function observes one statement snapshot. Nothing returned
 -- here is a lease, a publication certificate, or permission to serve later.
 perform expansion_assert(exists(select from unified_state s join unified_cuts c on c.digest=s.active_cut
  join expansion_state x on x.active_cut=c.expansion_cut join overlap_priority_cuts p on p.unified_cut=c.digest
  cross join lts_recognition_shadow_control.scope control
  where s.singleton and s.active_cut=p_cut and x.fenced and control.singleton and not control.paused)
  and not exists(select from strict_restore where quarantine_epoch is not null)
  and legacy_bridge_valid(), 'ownership read unavailable custody');
 checkpoint_doc:=strict_journal_digest();
 perform expansion_assert(checkpoint_doc->>'journalDigest'=p_checkpoint, 'ownership read stale checkpoint');
 perform expansion_assert(not exists(select from lts_recognition_delta.cuts)
  and (select withdrawn from lts_recognition_projection.publication where singleton), 'ownership read requires fenced publication');
 perform expansion_assert((select count(*) from unified_entries) between 1 and 256
  and not exists(select from expansion_revisions)
  and not exists(select from lts_recognition_projection.outbox where projected_at is null), 'ownership read incomplete or unsupported journal');
 for e in select * from unified_entries order by work_id collate "C" loop
   select * into strict orig from unified_origins u where u.valuation_digest=e.valuation_digest;
   select * into strict m from movements z where z.digest=orig.movement_digest;
   select * into strict v from valuations z where z.digest=m.valuation_digest;
   select * into strict a from authorizations z where z.id=m.authorization_id;
   select * into strict out_row from lts_recognition_projection.outbox z where (z.movement_sequence,z.movement_digest)=(m.sequence,m.digest);
   perform expansion_assert(e.purpose_id in ('expanded-recognition-shadow','mathematical:verified-impact','e02:checking-efficiency','e01:marginal-shortening-shadow')
     and (orig.work_id,orig.achievement_digest)=(e.work_id,e.achievement_digest)
     and (m.work_id,m.purpose_id,m.valuation_digest)=(e.work_id,e.purpose_id,e.valuation_digest)
     and (v.work_id,v.purpose_id)=(e.work_id,e.purpose_id)
     and m.previous_movement_digest is null and v.previous_movement_digest is null and a.previous_movement_digest is null
     and (a.valuation_digest,a.evidence_digest)=(v.digest,e.accounting_digest) and a.coverage='complete' and a.overlap='clear'
     and exists(select from unified_authorizations z where (z.authorization_id,z.cut_digest,z.valuation_digest)=(a.id,e.cut_digest,e.valuation_digest))
     and math_hash(v.payload)=v.digest and v.facts=v.payload::jsonb and v.facts->>'workId'=e.work_id and v.facts->>'purposeId'=e.purpose_id
     and v.facts->>'policyDigest'=e.entry->>'policyDigest' and e.entry->>'effectDigest'=orig.achievement_digest
     and expansion_digest(e.entry->>'sourceDigest') and (e.entry->'selection'->>'targetId') ~ '^[A-Za-z0-9_][A-Za-z0-9_.:''-]{0,159}$'
     and e.entry->'units'=(select jsonb_agg(z.unit_digest order by z.unit_digest collate "C") from unified_origin_units z where z.achievement_digest=orig.achievement_digest)
     and e.entry->'units'=(select jsonb_agg(z.unit_digest order by z.unit_digest collate "C") from unified_cut_units z where (z.cut_digest,z.valuation_digest)=(e.cut_digest,e.valuation_digest))
     and out_row.projected_at is not null, 'ownership read original binding differs');
   select jsonb_agg(j.a->>'beneficiaryId' order by j.ord) into old_actors from jsonb_array_elements(v.facts->'allocations') with ordinality j(a,ord);
   perform expansion_assert(v.facts->'allocations'=ownership_allocations(e.work_id,e.purpose_id,(v.facts->>'amountMinor')::bigint,old_actors),'ownership read original shares differ');
   base_value:=ownership_read_value(v.facts,v.digest); current_value:=base_value;
   history_doc:=jsonb_build_array(jsonb_build_object('movementDigest',m.digest,'previousMovementDigest',null,'revisionDigest',null,'valuation',base_value));
   select * into n from movements z where z.previous_movement_digest=m.digest; has_successor:=found;
   select * into r from ownership_revisions z where z.original_movement=m.digest; has_registry:=found;
   perform expansion_assert(has_successor=has_registry,'ownership read pending or unbound correction');
   if has_successor then
     select * into strict next_v from valuations z where z.digest=n.valuation_digest;
     select * into strict next_a from authorizations z where z.id=n.authorization_id;
     h:=r.wire::jsonb->'custody'->'body';review_body:=r.wire::jsonb->'review'->'body';plan:=r.wire::jsonb->'result'->'plan';
     select jsonb_agg(j.a->>'beneficiaryId' order by j.ord) into next_actors from jsonb_array_elements(next_v.facts->'allocations') with ordinality j(a,ord);
     expected_actors:=review_body->'beneficiaries';
     perform expansion_assert(n.sequence>m.sequence and (n.work_id,n.purpose_id)=(e.work_id,e.purpose_id)
       and (next_v.work_id,next_v.purpose_id,next_v.previous_movement_digest)=(e.work_id,e.purpose_id,m.digest)
       and (r.work_id,r.purpose_id,r.original_valuation,r.valuation_digest,r.payload)=(e.work_id,e.purpose_id,v.digest,next_v.digest,next_v.payload)
       and math_hash(r.wire)=r.digest and math_hash(next_v.payload)=next_v.digest and next_v.facts=next_v.payload::jsonb
       and (next_a.valuation_digest,next_a.evidence_digest,next_a.previous_movement_digest)=(next_v.digest,r.accounting_digest,m.digest)
       and r.accounting_digest=expansion_hash(jsonb_build_array('lts.recognition.ownership-accounting.v1',r.digest,next_v.digest))
       and next_a.coverage='complete' and next_a.overlap='clear'
       and exists(select from ownership_revision_authorizations z where (z.authorization_id,z.revision_digest)=(next_a.id,r.digest))
       and exists(select from lts_recognition_projection.outbox z where (z.movement_sequence,z.movement_digest)=(n.sequence,n.digest) and z.projected_at is not null)
       and not exists(select from movements z where z.previous_movement_digest=n.digest)
       and h=jsonb_build_object('schema','lts.recognition.ownership-opening.v1','mode','synthetic-shadow-only',
         'workId',e.work_id,'purposeId',e.purpose_id,'effectDigest',orig.achievement_digest,'policyDigest',e.entry->>'policyDigest',
         'sourceDigest',e.entry->>'sourceDigest','sourceCutDigest',e.cut_digest,'originalMovementDigest',m.digest,'previousMovementDigest',m.digest,
         'originalValuationDigest',v.digest,'previousValuationDigest',v.digest,'units',e.entry->'units','complete',true,'earned',false)
       and plan->>'candidateDigest'=next_v.digest and plan->>'candidateWire'=next_v.payload
       and plan->>'previousMovementDigest'=m.digest and plan->'earned'='false'::jsonb and plan->'postingAuthorized'='false'::jsonb
       and r.wire::jsonb->'result'->>'planDigest'=expansion_hash(plan)
       and (next_v.facts-'allocations'-'evidenceDigest')=(v.facts-'allocations'-'evidenceDigest')
       and next_v.facts->>'evidenceDigest'=expansion_hash(jsonb_build_array('lts.recognition.ownership-revision-evidence.v1',expansion_hash(h),
          expansion_fact_digest(r.wire::jsonb->'custody','all-family-ownership-head'),expansion_fact_digest(r.wire::jsonb->'review','all-family-ownership-review')))
       and next_v.facts->'allocations'=ownership_allocations(e.work_id,e.purpose_id,(v.facts->>'amountMinor')::bigint,expected_actors)
       and next_actors=expected_actors and next_actors<>old_actors
       and ownership_wire(v.payload,e.purpose_id,next_v.facts)=next_v.payload, 'ownership read correction binding differs');
     current_value:=ownership_read_value(next_v.facts,next_v.digest);
     history_doc:=history_doc||jsonb_build_array(jsonb_build_object('movementDigest',n.digest,'previousMovementDigest',m.digest,'revisionDigest',r.digest,'valuation',current_value));
     correction_count:=correction_count+1;
   end if;
   records_doc:=records_doc||jsonb_build_array(jsonb_build_object('workId',e.work_id,'purposeId',e.purpose_id,'targetId',e.entry->'selection'->>'targetId',
     'sourceCutDigest',e.cut_digest,'effectDigest',orig.achievement_digest,'sourceDigest',e.entry->>'sourceDigest',
     'capturedAt',to_char(out_row.recorded_at at time zone 'UTC','YYYY-MM-DD"T"HH24:MI:SS"Z"'),
     'status',case when has_successor then 'corrected' else 'recognized' end,'current',current_value,'history',history_doc,'earned',false));
   record_count:=record_count+1;total:=total+(current_value->>'amountMinor')::numeric;
 end loop;
 perform expansion_assert(record_count=(select count(*) from unified_origins)
   and correction_count=(select count(*) from ownership_revisions)
   and record_count+correction_count=(select count(*) from movements)
   and record_count+correction_count=(select count(*) from lts_recognition_projection.outbox)
   and total between 1 and 9007199254740991, 'ownership read incomplete movement census');
 -- Match both the head totals and the exact projected activity. Aggregate only
 -- CURRENT allocations; historical beneficiaries never enter current totals.
 select coalesce(jsonb_object_agg(q.actor,q.minor),'{}'::jsonb) into balances_doc from (
   select j.a->>'beneficiaryId' actor,sum((j.a->>'minor')::numeric) minor
   from jsonb_array_elements(records_doc) z(r) cross join lateral jsonb_array_elements(z.r->'current'->'allocations') j(a)
   group by j.a->>'beneficiaryId') q;
 select coalesce(jsonb_object_agg(beneficiary_id,amount_minor),'{}'::jsonb) into projected_doc from lts_recognition_projection.beneficiary_totals where amount_minor<>0;
 perform expansion_assert(balances_doc=projected_doc and total=(select sum(value::numeric) from jsonb_each_text(balances_doc))
   and not exists(select from lts_recognition_projection.beneficiary_totals where amount_minor<0)
   and not exists(select from (
    select journal_movement.sequence movement_sequence,journal_delta.beneficiary_id,sum(journal_delta.delta_minor::numeric) delta_minor
    from movements journal_movement join movement_deltas journal_delta on journal_delta.movement_digest=journal_movement.digest
    group by journal_movement.sequence,journal_delta.beneficiary_id having sum(journal_delta.delta_minor::numeric)<>0
   ) x full join lts_recognition_projection.beneficiary_activity y using(movement_sequence,beneficiary_id)
   where x.delta_minor is distinct from y.delta_minor), 'ownership read projection differs');
 return jsonb_build_object('schema','lts.recognition.ownership-read-rehearsal.v1','activeCut',p_cut,'journalDigest',p_checkpoint,
   'records',records_doc,'balances',balances_doc,'totalMinor',total,'earned',false,'publicationAuthorized',false);
end $$;
revoke all on function lts_automated_points.ownership_read_value(jsonb,text),lts_automated_points.ownership_read_rehearsal(text,text) from public;
commit;
