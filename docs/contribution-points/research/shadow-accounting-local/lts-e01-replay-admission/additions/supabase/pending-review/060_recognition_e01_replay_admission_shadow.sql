-- Disposable local NONPOSTING replay admission. Separate branch after 057.
-- No change to valuations, authorizations, movements, outbox, balances, original
-- interval reservations or existing publication/rotation fences. External
-- custodian must verify exact Ed25519 witnesses; SQL verifies their binding and
-- independently reconstructs the complete scope plan from the real journal.
begin;
select lts_automated_points.require_shadow();
select lts_automated_points.expansion_assert(not exists(select from lts_recognition_delta.cuts)
  and (select withdrawn from lts_recognition_projection.publication where singleton), 'E01 replay admission requires fenced publication');
create table lts_automated_points.e01_replay_admissions (
 scope_digest text primary key, digest text unique not null, wire text not null,
 marginal_cut text not null references lts_automated_points.marginal_cuts(digest),
 active_cut text not null references lts_automated_points.unified_cuts(digest),
 opening_checkpoint text not null, plan_digest text not null
);
revoke all on lts_automated_points.e01_replay_admissions from public;
create function lts_automated_points.keep_e01_replay_admission() returns trigger
language plpgsql set search_path=pg_catalog as $$
begin
 raise exception 'E01 replay admission is immutable';
end $$;
create trigger e01_replay_admission_immutable before update or delete or truncate on lts_automated_points.e01_replay_admissions
 for each statement execute function lts_automated_points.keep_e01_replay_admission();

-- Preserve the exact inherited journal digest as the plan's opening pin.
-- The strict restore digest now also covers the immutable admission metadata.
alter function lts_automated_points.strict_journal_digest() rename to strict_journal_digest_before_e01_replay;
create function lts_automated_points.strict_journal_digest() returns jsonb
language plpgsql stable security definer set search_path=pg_catalog,lts_automated_points as $$
#variable_conflict error
declare old_checkpoint jsonb; admission_count bigint; admission_hash text;
begin
 old_checkpoint:=strict_journal_digest_before_e01_replay();
 select count(*),math_hash(coalesce(string_agg(math_hash(to_jsonb(row_data)::text),'' order by row_data.scope_digest collate "C"),''))
 into admission_count,admission_hash from e01_replay_admissions row_data;
 perform expansion_assert(admission_count<=1,'E01 replay admission exceeds one-scope local bound');
 return old_checkpoint||jsonb_build_object('journalDigest',math_hash((old_checkpoint->>'journalDigest')||':'||admission_count::text||':'||admission_hash));
end $$;

create function lts_automated_points.e01_replay_plan(p_custody jsonb,p_review jsonb) returns jsonb
language plpgsql stable security invoker set search_path=pg_catalog,lts_automated_points set timezone='UTC' as $$
#variable_conflict error
declare
 opening_pin text; active_key text; marginal_key text; scope_key text; custody_key text; review_key text;
 snapshot_doc jsonb; cut_row marginal_cuts; bundle_doc jsonb; policy_doc jsonb; frontier_doc jsonb;
 original_rows jsonb; excluded_doc jsonb; excluded_effects jsonb; review_item jsonb; source_item jsonb;
 row_doc jsonb; record_doc jsonb; original_value jsonb; current_value jsonb; history_doc jsonb;
 plan_rows jsonb:='[]'::jsonb; before_shares jsonb; after_shares jsonb; owner_ids jsonb; before_view jsonb;
 overlap_doc jsonb; row_deltas jsonb; closing_balances jsonb; delta_balances jsonb;
 effect_key text; work_key text; prior_unit text; next_unit text; original_move text; head_move text; head_value text;
 action_name text; is_excluded boolean; has_record boolean; idx integer:=0;
 anchor_chars numeric; opening_best numeric; live_best numeric; next_best numeric; prior_best numeric;
 old_best numeric; original_best numeric; old_next numeric; opening_value numeric; running_value numeric; next_value numeric;
 old_running numeric; old_value numeric; new_value numeric; old_total numeric:=0; new_total numeric:=0;
 global_before numeric; global_after numeric; positive_count integer:=0; opened_count integer:=0; reversed_count integer:=0; revised_count integer:=0;
begin
 perform require_shadow();
 custody_key:=expansion_fact_digest(p_custody,'e01-replay-scope-head');
 review_key:=expansion_fact_digest(p_review,'e01-replay-invalidation-review');
 opening_pin:=strict_journal_digest_before_e01_replay()->>'journalDigest';
 perform expansion_assert(p_custody->'body'->>'journalDigest'=opening_pin,'E01 replay stale opening checkpoint');
 select s.active_cut into strict active_key from unified_state s where s.singleton;
 perform expansion_assert(active_key is not null and not exists(select from strict_restore where quarantine_epoch is not null), 'E01 replay unavailable custody');
 select * into strict cut_row from marginal_cuts;
 marginal_key:=cut_row.digest;
 perform expansion_assert(math_hash(cut_row.wire)=marginal_key,'E01 retained cut bytes differ');
 bundle_doc:=cut_row.wire::jsonb;
 perform expansion_assert(expansion_canonical(bundle_doc)=cut_row.wire and bundle_doc->>'schema'='lts.e01.marginal-journal-input.v1'
  and bundle_doc->>'mode'='synthetic-shadow-only' and bundle_doc->'earned'='false'::jsonb,'E01 retained cut format differs');
 policy_doc:=bundle_doc->'policy'->'body';frontier_doc:=bundle_doc->'frontier'->'body';scope_key:=frontier_doc->>'scopeDigest';original_rows:=bundle_doc->'rows';
 perform expansion_assert(expansion_digest(scope_key) and jsonb_typeof(original_rows)='array' and jsonb_array_length(original_rows) between 1 and 128
  and frontier_doc->'completeHistory'='true'::jsonb and frontier_doc->>'policyDigest'=expansion_fact_digest(bundle_doc->'policy','e01-marginal-policy'), 'E01 incomplete retained scope');
 -- Exact private reader already independently verifies 056 ownership heads,
 -- all unrelated records, source reservations, projected activity and totals.
 snapshot_doc:=ownership_read_rehearsal(active_key,strict_journal_digest()->>'journalDigest');
 snapshot_doc:=jsonb_set(snapshot_doc,'{journalDigest}',to_jsonb(opening_pin));
 perform expansion_assert(p_custody->'body'=jsonb_build_object('mode','synthetic-shadow-only','activeCut',active_key,'journalDigest',opening_pin,
  'snapshotDigest',expansion_hash(snapshot_doc),'marginalCutDigest',marginal_key,'scopeDigest',scope_key,'complete',true,'earned',false), 'E01 replay scope custody differs');
 perform expansion_assert(p_custody->>'issuer'<>p_review->>'issuer' and not exists(
  select from (select bundle_doc->'policy' x union all select bundle_doc->'frontier' union all
    select j.r->'measurement' from jsonb_array_elements(original_rows) j(r) union all select j.r->'ownership' from jsonb_array_elements(original_rows) j(r)) receipts
  where receipts.x->>'issuer' in (p_custody->>'issuer',p_review->>'issuer')), 'E01 replay role aliases');
 excluded_doc:=p_review->'body'->'invalidations';
 perform expansion_assert(jsonb_typeof(excluded_doc)='array' and jsonb_array_length(excluded_doc) between 1 and 128
  and p_review->'body'=jsonb_build_object('mode','synthetic-shadow-only','custodyDigest',custody_key,'disposition','exclude-candidates-replay-entire-scope',
   'invalidations',excluded_doc,'complete',true,'retainedMeasurementsValid',true,'openingFrontierUnchanged',true,'earned',false), 'E01 replay incomplete review');
 select jsonb_agg(q.effect order by q.effect collate "C") into excluded_effects from (select distinct j.r->>'effectDigest' effect from jsonb_array_elements(excluded_doc) j(r)) q;
 perform expansion_assert(expansion_units(excluded_effects,128) and excluded_effects=(select jsonb_agg(j.r->>'effectDigest' order by j.ord) from jsonb_array_elements(excluded_doc) with ordinality j(r,ord)), 'E01 replay duplicate or unordered invalidations');
 for review_item in select j.r from jsonb_array_elements(excluded_doc) j(r) loop
  select j.r into strict source_item from jsonb_array_elements(original_rows) j(r) where j.r->>'effectDigest'=review_item->>'effectDigest';
  perform expansion_assert(review_item=jsonb_build_object('effectDigest',source_item->>'effectDigest','selectionDigest',source_item->>'selectionDigest',
   'measurementDigest',expansion_fact_digest(source_item->'measurement','e01-verified-comparison'),'witnessDigest',review_item->>'witnessDigest')
   and expansion_digest(review_item->>'witnessDigest'),'E01 invalidation comparison binding differs');
 end loop;
 anchor_chars:=expansion_int(frontier_doc->'anchorChars',1,9007199254740991);
 opening_best:=expansion_int(frontier_doc->'bestPriorChars',1,anchor_chars);live_best:=opening_best;original_best:=opening_best;
 opening_value:=marginal_cumulative(policy_doc,anchor_chars,opening_best);running_value:=opening_value;old_running:=opening_value;
 for row_doc in select j.r from jsonb_array_elements(original_rows) j(r) loop
  idx:=idx+1;effect_key:=row_doc->>'effectDigest';
  perform expansion_assert(expansion_digest(effect_key) and not exists(select from jsonb_array_elements(plan_rows) j(r) where j.r->>'effectDigest'=effect_key),'E01 duplicate effect in original scope');
  work_key:='e01m:'||expansion_hash(jsonb_build_array('lts.e01.marginal-work.v1',scope_key,effect_key));
  old_best:=original_best;
  original_best:=least(original_best,expansion_int(row_doc->'measurement'->'body'->'normalizedChars',1,9007199254740991));
  old_next:=marginal_cumulative(policy_doc,anchor_chars,original_best);old_value:=old_next-old_running;old_running:=old_next;
  perform expansion_assert(row_doc->'previousBestChars'=to_jsonb(old_best) and row_doc->'bestChars'=to_jsonb(original_best)
   and row_doc->'marginalMinor'=to_jsonb(old_value) and row_doc->'cumulativeMinor'=to_jsonb(old_running),'E01 original chronology or value differs');
  original_value:=row_doc->'valuation';
  select j.r into record_doc from jsonb_array_elements(snapshot_doc->'records') j(r) where j.r->>'workId'=work_key;has_record:=found;
  prior_unit:=null;original_move:=null;head_move:=null;head_value:=null;before_shares:='[]'::jsonb;
  if old_value>0 then
   positive_count:=positive_count+1;history_doc:=record_doc->'history';current_value:=record_doc->'current';
   prior_unit:=expansion_hash(jsonb_build_array('lts.e01.marginal-length-interval.v1',scope_key,old_best,original_best));
   perform expansion_assert(has_record and record_doc->>'purposeId'='e01:marginal-shortening-shadow'
    and record_doc->>'effectDigest'=effect_key and record_doc->>'sourceDigest'=row_doc->>'sourceDigest' and record_doc->>'targetId'=frontier_doc->>'targetId'
    and history_doc->0->'valuation'->>'resultDigest'=row_doc->>'valuationDigest'
    and history_doc->0->'valuation'->'amountMinor'=to_jsonb(old_value) and current_value->'amountMinor'=to_jsonb(old_value)
    and history_doc->0->'valuation'->'policyDigest'=original_value->'policyDigest' and current_value->'policyDigest'=original_value->'policyDigest'
    and history_doc->0->'valuation'->'ruleId'=original_value->'ruleId' and current_value->'ruleId'=original_value->'ruleId'
    and history_doc->0->'valuation'->'allocations'=(select jsonb_agg(jsonb_build_object('beneficiaryId',j.a->>'beneficiaryId','minor',j.a->'minor') order by j.ord) from jsonb_array_elements(original_value->'allocations') with ordinality j(a,ord))
    and original_value->'newUnits'=jsonb_build_array(prior_unit)
    and exists(select from marginal_entries e where (e.cut_digest,e.valuation_digest,e.accounting_digest,e.work_id,e.entry)=(marginal_key,row_doc->>'valuationDigest',row_doc->>'accountingDigest',work_key,row_doc)), 'E01 original or current marginal head differs');
   original_move:=history_doc->0->>'movementDigest';head_move:=history_doc->(jsonb_array_length(history_doc)-1)->>'movementDigest';head_value:=current_value->>'resultDigest';
   select jsonb_agg(j.a->>'beneficiaryId' order by j.ord) into owner_ids from jsonb_array_elements(current_value->'allocations') with ordinality j(a,ord);
   before_shares:=ownership_allocations(work_key,'e01:marginal-shortening-shadow',old_value::bigint,owner_ids);
   select jsonb_agg(jsonb_build_object('beneficiaryId',j.a->>'beneficiaryId','minor',j.a->'minor') order by j.ord) into before_view from jsonb_array_elements(before_shares) with ordinality j(a,ord);
   perform expansion_assert(before_view=current_value->'allocations','E01 current shares differ');
  else
   perform expansion_assert(not has_record and original_value='null'::jsonb and row_doc->'valuationDigest'='null'::jsonb and row_doc->'accountingDigest'='null'::jsonb
    and not exists(select from unified_entries e where e.work_id=work_key or e.achievement_digest=effect_key)
    and not exists(select from unified_origins o where o.work_id=work_key or o.achievement_digest=effect_key),'E01 zero candidate already has an award or alias');
   owner_ids:=row_doc->'ownership'->'body'->'beneficiaries';
   -- Validate the zero-row owner census even when it remains zero.
   perform ownership_allocations(work_key,'e01:marginal-shortening-shadow',jsonb_array_length(owner_ids),owner_ids);
  end if;
  is_excluded:=excluded_effects ? effect_key;prior_best:=live_best;
  if not is_excluded then live_best:=least(live_best,(row_doc->'measurement'->'body'->>'normalizedChars')::numeric);end if;
  next_value:=marginal_cumulative(policy_doc,anchor_chars,live_best);new_value:=next_value-running_value;running_value:=next_value;
  perform expansion_assert(new_value>=0 and new_value<=9007199254740991 and (new_value=0 or live_best<prior_best),'E01 replay amount or interval differs');
  next_unit:=null;after_shares:='[]'::jsonb;overlap_doc:='[]'::jsonb;
  if new_value>0 then
   next_unit:=expansion_hash(jsonb_build_array('lts.e01.marginal-length-interval.v1',scope_key,prior_best,live_best));
   after_shares:=ownership_allocations(work_key,'e01:marginal-shortening-shadow',new_value::bigint,owner_ids);
   select coalesce(jsonb_agg(jsonb_build_object('effectDigest',j.r->>'effectDigest','unitDigest',j.r->'valuation'->'newUnits'->>0,
    'overlap',jsonb_build_array(least(prior_best,(j.r->>'previousBestChars')::numeric),greatest(live_best,(j.r->>'bestChars')::numeric))) order by j.ord),'[]'::jsonb)
   into overlap_doc from jsonb_array_elements(original_rows) with ordinality j(r,ord)
   where (j.r->>'marginalMinor')::numeric>0 and least(prior_best,(j.r->>'previousBestChars')::numeric)>greatest(live_best,(j.r->>'bestChars')::numeric);
   -- A proposed interval hash may already belong to an original E01 effect
   -- (explicit supersession), but never to an unrelated reserved effect.
   perform expansion_assert(not exists(select from unified_origin_units u where u.unit_digest=next_unit
    and not exists(select from jsonb_array_elements(overlap_doc) j(r) where j.r->>'unitDigest'=u.unit_digest and j.r->>'effectDigest'=u.achievement_digest))
    and not exists(select from unified_cut_units u join unified_entries e using(cut_digest,valuation_digest) where u.unit_digest=next_unit
    and not exists(select from jsonb_array_elements(overlap_doc) j(r) where j.r->>'unitDigest'=u.unit_digest and j.r->>'effectDigest'=e.achievement_digest)),
    'E01 proposed interval conflicts with a different reserved effect');
  end if;
  select coalesce(jsonb_agg(jsonb_build_object('beneficiaryId',q.actor,'entitlementId',ownership_entitlement(work_key,'e01:marginal-shortening-shadow',q.actor),'minorDelta',q.delta) order by q.actor collate "C"),'[]'::jsonb)
  into row_deltas from (
   select coalesce(older.a->>'beneficiaryId',newer.a->>'beneficiaryId') actor,coalesce((newer.a->>'minor')::numeric,0)-coalesce((older.a->>'minor')::numeric,0) delta
   from jsonb_array_elements(before_shares) older(a) full join jsonb_array_elements(after_shares) newer(a) on older.a->>'beneficiaryId'=newer.a->>'beneficiaryId'
  ) q where q.delta<>0;
  perform expansion_assert(coalesce((select sum((j.r->>'minorDelta')::numeric) from jsonb_array_elements(row_deltas) j(r)),0)=new_value-old_value,'E01 replay row delta differs');
  action_name:=case when old_value>0 and new_value=0 then 'reverse' when old_value=0 and new_value>0 then 'open'
    when old_value>0 and new_value>0 and (old_value<>new_value or (old_best,original_best)<>(prior_best,live_best)) then 'revise'
    when old_value>0 then 'retain' else 'zero' end;
  opened_count:=opened_count+case when action_name='open' then 1 else 0 end;
  reversed_count:=reversed_count+case when action_name='reverse' then 1 else 0 end;
  revised_count:=revised_count+case when action_name='revise' then 1 else 0 end;
  plan_rows:=plan_rows||jsonb_build_array(jsonb_build_object('ordinal',idx,'effectDigest',effect_key,'workId',work_key,'sourceDigest',row_doc->>'sourceDigest',
   'selectionDigest',row_doc->>'selectionDigest','measurementDigest',expansion_fact_digest(row_doc->'measurement','e01-verified-comparison'),'excluded',is_excluded,
   'beforeMinor',old_value,'afterMinor',new_value,'beforeInterval',jsonb_build_array(old_best,original_best),'afterInterval',jsonb_build_array(prior_best,live_best),
   'beforeUnit',prior_unit,'afterUnit',next_unit,'originalMovement',original_move,'headMovement',head_move,'headValuation',head_value,'owners',owner_ids,
   'beforeAllocations',before_shares,'afterAllocations',after_shares,'deltas',row_deltas,'overlappingOriginalReservations',overlap_doc,'action',action_name));
  old_total:=old_total+old_value;new_total:=new_total+new_value;
 end loop;
 perform expansion_assert(old_total=(bundle_doc->>'totalMarginalMinor')::numeric and old_total=old_running-opening_value and new_total=running_value-opening_value and new_total<=old_total
  and positive_count=(select count(*) from marginal_entries)
  and positive_count=(select count(*) from jsonb_array_elements(snapshot_doc->'records') j(r) where j.r->>'purposeId'='e01:marginal-shortening-shadow'), 'E01 complete scope conservation differs');
 perform expansion_assert(not exists(select from jsonb_array_elements(plan_rows) j(r) where j.r->>'beforeUnit' is not null group by j.r->>'beforeUnit' having count(*)>1)
  and not exists(select from jsonb_array_elements(plan_rows) j(r) where j.r->>'afterUnit' is not null group by j.r->>'afterUnit' having count(*)>1), 'E01 duplicate interval reservation');
 -- Independently reconcile final heads and the proposed signed deltas.
 select coalesce(jsonb_object_agg(q.actor,q.minor),'{}'::jsonb) into closing_balances from (
  select k.actor,sum(k.minor) minor from (
   select j.a->>'beneficiaryId' actor,(j.a->>'minor')::numeric minor from jsonb_array_elements(snapshot_doc->'records') z(r)
   cross join lateral jsonb_array_elements(z.r->'current'->'allocations') j(a) where z.r->>'purposeId'<>'e01:marginal-shortening-shadow'
   union all select j.a->>'beneficiaryId',(j.a->>'minor')::numeric from jsonb_array_elements(plan_rows) z(r) cross join lateral jsonb_array_elements(z.r->'afterAllocations') j(a)
  ) k group by k.actor) q;
 select coalesce(jsonb_object_agg(q.actor,q.minor) filter(where q.minor<>0),'{}'::jsonb) into delta_balances from (
  select k.actor,sum(k.minor) minor from (
   select j.actor,j.minor::numeric from jsonb_each_text(snapshot_doc->'balances') j(actor,minor)
   union all select j.a->>'beneficiaryId',(j.a->>'minorDelta')::numeric from jsonb_array_elements(plan_rows) z(r) cross join lateral jsonb_array_elements(z.r->'deltas') j(a)
  ) k group by k.actor) q;
 global_before:=(snapshot_doc->>'totalMinor')::numeric;
 select coalesce(sum(j.minor::numeric),0) into global_after from jsonb_each_text(closing_balances) j(actor,minor);
 perform expansion_assert(closing_balances=delta_balances and global_after=global_before-old_total+new_total and global_after between 0 and 9007199254740991
  and not exists(select from jsonb_each_text(closing_balances) j(actor,minor) where j.minor::numeric<=0 or j.minor::numeric>9007199254740991), 'E01 prospective balances differ');
 return jsonb_build_object('schema','lts.e01.replay-plan.v1','mode','synthetic-shadow-only','activeCut',active_key,'journalDigest',opening_pin,
  'snapshotDigest',expansion_hash(snapshot_doc),'marginalCutDigest',marginal_key,'scopeDigest',scope_key,'policyDigest',frontier_doc->>'policyDigest',
  'custodyDigest',custody_key,'reviewDigest',review_key,'openingBestChars',opening_best,'originalBestChars',original_best,'proposedBestChars',live_best,
  'rows',plan_rows,'originalMinor',old_total,'proposedMinor',new_total,'globalBeforeMinor',global_before,'globalAfterMinor',global_after,'proposedBalances',closing_balances,
  'newlyPositive',opened_count,'reversed',reversed_count,'revised',revised_count,'earned',false,'postingAuthorized',false);
end $$;

create function lts_automated_points.reserve_e01_replay_admission(p_wire text,p_digest text) returns boolean
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
#variable_conflict error
declare doc jsonb; calculated jsonb; prior e01_replay_admissions; scope_key text;
begin
 perform require_shadow();
 perform expansion_assert(p_wire is not null and octet_length(p_wire) between 1 and 2097152 and math_hash(p_wire)=p_digest,'E01 replay custody bytes differ');
 doc:=p_wire::jsonb;
 perform expansion_assert(expansion_canonical(doc)=p_wire,'E01 replay noncanonical custody');
 -- Follow the existing custody lock order. No canonical pair lock is acquired
 -- while holding the exclusive custody lock, avoiding a pair/custody cycle.
 perform 1 from lts_recognition_shadow_control.scope where singleton for share;
 perform pg_advisory_xact_lock(270311,0);
 perform require_revision_custody();
 calculated:=e01_replay_plan(doc->'custody',doc->'review');
 perform expansion_assert(doc=jsonb_build_object('schema','lts.e01.replay-admission.v1','mode','synthetic-shadow-only','custody',doc->'custody','review',doc->'review',
  'plan',calculated,'planDigest',expansion_hash(calculated),'earned',false,'postingAuthorized',false),'E01 exact replay plan differs');
 scope_key:=calculated->>'scopeDigest';
 select * into prior from e01_replay_admissions x where x.scope_digest=scope_key;
 if found then
  perform expansion_assert((prior.digest,prior.wire)=(p_digest,p_wire),'E01 scope already has a competing replay admission');
  return false;
 end if;
 perform expansion_assert(not exists(select from e01_replay_admissions),'E01 only one local replay admission is qualified');
 insert into e01_replay_admissions values(scope_key,p_digest,p_wire,calculated->>'marginalCutDigest',calculated->>'activeCut',calculated->>'journalDigest',doc->>'planDigest');
 return true;
end $$;
revoke all on function lts_automated_points.keep_e01_replay_admission(),lts_automated_points.strict_journal_digest(),
 lts_automated_points.e01_replay_plan(jsonb,jsonb),lts_automated_points.reserve_e01_replay_admission(text,text) from public;
grant execute on function lts_automated_points.reserve_e01_replay_admission(text,text) to lts_recognition_shadow_custodian;
commit;
