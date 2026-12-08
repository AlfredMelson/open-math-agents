-- Disposable, first ownership-only correction rehearsal. Install after 054.
-- No parallel ledger. External signature verification is a trusted boundary,
-- not an SQL proof of real ownership. Existing native publication is fenced.
begin;
select lts_automated_points.require_shadow();
select lts_automated_points.expansion_assert(not exists(select from lts_recognition_delta.cuts), 'ownership rehearsal requires no certified public cuts');
alter table lts_recognition_projection.publication add constraint ownership_rehearsal_withdrawn check (withdrawn);
create function lts_automated_points.block_ownership_rehearsal_publication() returns trigger
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
begin
 raise exception 'ownership correction reader not qualified';
end $$;
create trigger ownership_rehearsal_publication_fence before insert or update on lts_recognition_delta.cuts
 for each row execute function lts_automated_points.block_ownership_rehearsal_publication();

create table lts_automated_points.ownership_revisions (
 digest text primary key, wire text not null,
 valuation_digest text not null unique, payload text not null,
 accounting_digest text not null unique,
 work_id text not null unique, purpose_id text not null,
 original_movement text not null unique references lts_automated_points.movements(digest),
 original_valuation text not null references lts_automated_points.valuations(digest)
);
create table lts_automated_points.ownership_revision_authorizations (
 authorization_id text primary key references lts_automated_points.authorizations(id),
 revision_digest text not null references lts_automated_points.ownership_revisions(digest)
);
revoke all on lts_automated_points.ownership_revisions,lts_automated_points.ownership_revision_authorizations from public;

-- Exact origin, original family-specific binding, and permanent reservation.
-- The caller holds the canonical pair lock, plus the active-custody lock.
create function lts_automated_points.ownership_original_head(p_movement text) returns jsonb
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare m movements; v valuations; a authorizations; e unified_entries; orig unified_origins; units jsonb; p text;
begin
 select * into strict m from movements where digest=p_movement;
 select * into strict v from valuations where digest=m.valuation_digest;
 select * into strict a from authorizations where id=m.authorization_id;
 select u.* into strict e from unified_authorizations b join unified_entries u using(cut_digest,valuation_digest) where b.authorization_id=a.id;
 select * into strict orig from unified_origins where movement_digest=m.digest;
 p:=m.purpose_id;
 select jsonb_agg(unit_digest order by unit_digest collate "C") into units from unified_origin_units where achievement_digest=orig.achievement_digest;
 perform expansion_assert(p in ('expanded-recognition-shadow','mathematical:verified-impact','e02:checking-efficiency','e01:marginal-shortening-shadow')
   and m.previous_movement_digest is null and v.previous_movement_digest is null and a.previous_movement_digest is null
   and (select x.digest from movements x where (x.work_id,x.purpose_id)=(m.work_id,m.purpose_id) order by x.sequence desc limit 1)=m.digest
   and (v.work_id,v.purpose_id)=(m.work_id,m.purpose_id) and (e.work_id,e.purpose_id)=(m.work_id,m.purpose_id)
   and a.valuation_digest=v.digest and a.evidence_digest=e.accounting_digest and a.coverage='complete' and a.overlap='clear'
   and e.valuation_digest=v.digest and orig.work_id=m.work_id and orig.valuation_digest=v.digest and orig.achievement_digest=e.achievement_digest
   and math_hash(v.payload)=v.digest and v.facts=v.payload::jsonb and v.facts->>'workId'=m.work_id and v.facts->>'purposeId'=p
   and v.facts->>'policyDigest'=e.entry->>'policyDigest' and e.entry->>'effectDigest'=orig.achievement_digest
   and expansion_digest(e.entry->>'sourceDigest') and expansion_units(units) and jsonb_array_length(units)>0 and units=e.entry->'units'
   and units=(select jsonb_agg(unit_digest order by unit_digest collate "C") from unified_cut_units where cut_digest=e.cut_digest and valuation_digest=v.digest)
   and expansion_int(v.facts->'amountMinor',1,9007199254740991)>0, 'ownership original head or reservation differs');
 if p='expanded-recognition-shadow' then
   perform expansion_assert(v.facts->>'achievementDigest'=orig.achievement_digest and v.facts->'newUnits'=units
     and exists(select from expansion_origins o where o.work_id=m.work_id and o.movement_digest=m.digest and o.achievement_digest=orig.achievement_digest)
     and units=(select jsonb_agg(unit_digest order by unit_digest collate "C") from expansion_origin_units where work_id=m.work_id)
     and exists(select from expansion_cut_entries x join unified_cuts c on c.expansion_cut=x.cut_digest where c.digest=e.cut_digest and x.valuation_digest=v.digest and x.accounting_digest=a.evidence_digest and x.entry->'valuation'=v.facts), 'ownership expansion origin differs');
 elsif p='e01:marginal-shortening-shadow' then
   perform expansion_assert(v.facts->>'achievementDigest'=orig.achievement_digest and v.facts->'newUnits'=units
     and exists(select from marginal_entries x join marginal_cuts c on c.digest=x.cut_digest join unified_cuts u on u.expansion_cut=c.expansion_cut where u.digest=e.cut_digest and x.valuation_digest=v.digest and x.accounting_digest=a.evidence_digest and x.entry->'valuation'=v.facts), 'ownership marginal origin differs');
 elsif p='mathematical:verified-impact' then
   perform expansion_assert(exists(select from mathematical_bindings b join general_mathematical_achievements g on (g.cut_digest,g.decision_digest)=(b.cut_digest,b.decision_digest)
      join general_mathematical_origins o on o.achievement_digest=g.achievement_digest where (b.valuation_digest,b.accounting_digest)=(v.digest,a.evidence_digest)
      and o.work_id=m.work_id and o.movement_digest=m.digest and g.achievement_digest=orig.achievement_digest), 'ownership mathematical origin differs');
 else
   perform expansion_assert(exists(select from semantic_bindings b join semantic_origins o on o.transition_digest=b.transition_digest
      where (b.valuation_digest,b.accounting_digest)=(v.digest,a.evidence_digest) and b.work_id=m.work_id and o.work_id=m.work_id and o.movement_digest=m.digest), 'ownership efficiency origin differs');
 end if;
 return jsonb_build_object('schema','lts.recognition.ownership-opening.v1','mode','synthetic-shadow-only','workId',m.work_id,'purposeId',p,
 'effectDigest',orig.achievement_digest,'policyDigest',e.entry->>'policyDigest','sourceDigest',e.entry->>'sourceDigest','sourceCutDigest',e.cut_digest,
 'originalMovementDigest',m.digest,'previousMovementDigest',m.digest,'originalValuationDigest',v.digest,'previousValuationDigest',v.digest,'units',units,'complete',true,'earned',false);
end $$;

create function lts_automated_points.ownership_entitlement(w text,p text,a text) returns text
language sql immutable strict set search_path=pg_catalog,lts_automated_points as $$
 select expansion_hash(case when p in ('expanded-recognition-shadow','e01:marginal-shortening-shadow') then jsonb_build_array('lts.expansion.entitlement.v1',w,a) else jsonb_build_array(w,p,a) end)
$$;
create function lts_automated_points.ownership_allocations(w text,p text,n bigint,owners jsonb) returns jsonb
language plpgsql immutable set search_path=pg_catalog,lts_automated_points as $$
declare count_owners integer; canonical_owners jsonb; result jsonb;
begin
 perform expansion_assert(jsonb_typeof(owners)='array','ownership census must be array');
 count_owners:=jsonb_array_length(owners);
 perform expansion_assert(count_owners between 1 and 50 and count_owners<=n and n between 1 and 9007199254740991,'ownership census bound');
 perform expansion_assert(not exists(select from jsonb_array_elements(owners) j(a) where jsonb_typeof(a)<>'string' or (a#>>'{}') !~ '^github:[1-9][0-9]{0,19}$'), 'ownership census identity');
 perform expansion_assert(not exists(select from jsonb_array_elements_text(owners) j(a) where substring(a from 8)::numeric>18446744073709551615),'ownership census identity range');
 select jsonb_agg(a order by a collate "C") into canonical_owners from (select distinct a from jsonb_array_elements_text(owners) j(a)) q;
 perform expansion_assert(canonical_owners=owners,'ownership census not unique and ordered');
 select jsonb_agg(jsonb_build_object('beneficiaryId',a,'entitlementId',ownership_entitlement(w,p,a),'minor',n/count_owners+case when ord<=n%count_owners then 1 else 0 end) order by ord)
 into result from jsonb_array_elements_text(owners) with ordinality j(a,ord);
 return result;
end $$;

-- Incumbent family wires use JSON.stringify insertion order; modern family
-- wires use canonical JSON. Reconstruct rather than trusting supplied bytes.
create function lts_automated_points.ownership_wire(original text,p text,replacement jsonb) returns text
language plpgsql immutable set search_path=pg_catalog,lts_automated_points as $$
declare result text; shares text;
begin
 if p in ('expanded-recognition-shadow','e01:marginal-shortening-shadow') then return expansion_canonical(replacement);end if;
 select '['||string_agg('{"beneficiaryId":'||to_jsonb(a->>'beneficiaryId')::text||',"entitlementId":'||to_jsonb(a->>'entitlementId')::text||',"minor":'||(a->>'minor')||'}',',' order by ord)||']'
 into shares from jsonb_array_elements(replacement->'allocations') with ordinality j(a,ord);
 select '{'||string_agg(to_jsonb(k)::text||':'||case k when 'allocations' then shares when 'evidenceDigest' then (replacement->'evidenceDigest')::text else value::text end,',' order by ord)||'}'
 into result from json_each(original::json) with ordinality j(k,value,ord);
 perform expansion_assert(result::jsonb=replacement,'ownership legacy wire reconstruction differs');return result;
end $$;

create function lts_automated_points.register_ownership_revision(p_wire text,p_digest text) returns boolean
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare doc jsonb; h jsonb; r jsonb; plan jsonb; expected jsonb; old_v valuations; w text; p text; original text; head_digest text; cd text; rd text;
 owners jsonb; prior_owners jsonb; next_alloc jsonb; new_value jsonb; candidate text; candidate_digest text; changes jsonb; n bigint;
begin
 perform require_shadow();
 perform expansion_assert(octet_length(p_wire) between 1 and 262144 and math_hash(p_wire)=p_digest,'ownership custody bytes changed');
 doc:=p_wire::jsonb;
 perform expansion_assert(expansion_canonical(doc)=p_wire and jsonb_typeof(doc)='object' and (select count(*) from jsonb_object_keys(doc))=3 and doc ?& array['custody','review','result'],'ownership custody shape');
 h:=doc->'custody'->'body';r:=doc->'review'->'body';plan:=doc->'result'->'plan';w:=h->>'workId';p:=h->>'purposeId';original:=h->>'originalMovementDigest';
 perform expansion_assert(valid_id(w) and p in ('expanded-recognition-shadow','mathematical:verified-impact','e02:checking-efficiency','e01:marginal-shortening-shadow') and expansion_digest(original),'ownership correction identity');
 perform pg_advisory_xact_lock(270292,hashtext(w||chr(31)||p));
 perform require_revision_custody();
 perform pg_advisory_xact_lock(270320,2);
 if exists(select from ownership_revisions x where x.digest=p_digest and x.wire=p_wire) then return false;end if;
 perform expansion_assert(not exists(select from ownership_revisions x where x.work_id=w or x.original_movement=original)
   and not exists(select from expansion_revisions x where x.work_id=w or x.previous_movement=original),'ownership predecessor already reserved');
 perform expansion_assert(h=ownership_original_head(original),'ownership exact opening head differs');
 head_digest:=expansion_hash(h);cd:=expansion_fact_digest(doc->'custody','all-family-ownership-head');rd:=expansion_fact_digest(doc->'review','all-family-ownership-review');
 perform expansion_assert(doc->'custody'->>'issuer'<>doc->'review'->>'issuer' and expansion_digest(r->>'witnessDigest') and r=jsonb_build_object('mode','synthetic-shadow-only','headDigest',cd,'disposition','correct-ownership-only','beneficiaries',r->'beneficiaries','witnessDigest',r->>'witnessDigest','complete',true,'earned',false),'ownership exact independent review differs');
 select * into strict old_v from valuations where digest=h->>'originalValuationDigest';n:=(old_v.facts->>'amountMinor')::bigint;owners:=r->'beneficiaries';
 select jsonb_agg(a->>'beneficiaryId' order by ord) into prior_owners from jsonb_array_elements(old_v.facts->'allocations') with ordinality j(a,ord);
 perform expansion_assert(old_v.facts->'allocations'=ownership_allocations(w,p,n,prior_owners),'ownership original allocations differ');
 next_alloc:=ownership_allocations(w,p,n,owners);
 perform expansion_assert(next_alloc<>old_v.facts->'allocations','ownership no-op');
 new_value:=old_v.facts||jsonb_build_object('allocations',next_alloc,'evidenceDigest',expansion_hash(jsonb_build_array('lts.recognition.ownership-revision-evidence.v1',head_digest,cd,rd)));
 candidate:=ownership_wire(old_v.payload,p,new_value);candidate_digest:=math_hash(candidate);
 select jsonb_agg(jsonb_build_object('beneficiaryId',actor,'entitlementId',ownership_entitlement(w,p,actor),'minorDelta',delta) order by actor collate "C") into changes
 from (select coalesce(b.a->>'beneficiaryId',a.a->>'beneficiaryId') actor,coalesce((b.a->>'minor')::bigint,0)-coalesce((a.a->>'minor')::bigint,0) delta
   from jsonb_array_elements(old_v.facts->'allocations') a(a) full join jsonb_array_elements(next_alloc) b(a) on a.a->>'beneficiaryId'=b.a->>'beneficiaryId') q where delta<>0;
 expected:=jsonb_build_object('schema','lts.recognition.ownership-correction-preflight.v1','mode','synthetic-shadow-only','workId',w,'purposeId',p,
 'effectDigest',h->>'effectDigest','policyDigest',h->>'policyDigest','sourceCutDigest',h->>'sourceCutDigest','headDigest',head_digest,'custodyDigest',cd,'reviewDigest',rd,
 'originalMovementDigest',original,'previousMovementDigest',original,'originalValuationDigest',old_v.digest,'reservedUnits',h->'units','amountMinor',n,'candidateWire',candidate,
 'candidateDigest',candidate_digest,'deltas',changes,'earned',false,'postingAuthorized',false);
 perform expansion_assert(plan=expected and doc->'result'=jsonb_build_object('status','prepared-nonposting-ownership-correction','plan',expected,'planDigest',expansion_hash(expected),'earned',false,'postingAuthorized',false),'ownership candidate differs from independent SQL calculation');
 perform expansion_assert((select count(*) from (select 1 from ownership_revisions limit 4097) q)<4096,'ownership registry bound');
 insert into ownership_revisions values(p_digest,p_wire,candidate_digest,candidate,expansion_hash(jsonb_build_array('lts.recognition.ownership-accounting.v1',p_digest,candidate_digest)),w,p,original,old_v.digest);
 return true;
end $$;

create function lts_automated_points.require_ownership_binding(p_value text,p_account text,p_parent text) returns void
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare o ownership_revisions;
begin
 perform require_revision_custody();
 select * into strict o from ownership_revisions where valuation_digest=p_value;
 perform expansion_assert(o.accounting_digest=p_account and o.original_movement=p_parent and math_hash(o.wire)=o.digest and math_hash(o.payload)=o.valuation_digest
 and (o.wire::jsonb->'custody'->'body')=ownership_original_head(o.original_movement)
 and exists(select from valuations v where v.digest=p_value and (v.work_id,v.purpose_id,v.payload,v.previous_movement_digest)=(o.work_id,o.purpose_id,o.payload,o.original_movement) and v.facts=v.payload::jsonb),'ownership exact live accounting binding required');
end $$;

create function lts_automated_points.stage_ownership_valuation(p_payload text,p_value text,p_parent text) returns jsonb
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare o ownership_revisions; saved valuations;
begin
 perform require_shadow();select * into strict o from ownership_revisions where valuation_digest=p_value;
 perform pg_advisory_xact_lock(270292,hashtext(o.work_id||chr(31)||o.purpose_id));perform require_revision_custody();
 perform expansion_assert(o.payload=p_payload and o.original_movement=p_parent and math_hash(p_payload)=p_value,'ownership scorer exact bytes and predecessor required');
 select * into saved from valuations where digest=p_value;
 if found then perform expansion_assert(saved.payload=p_payload and saved.previous_movement_digest=p_parent,'ownership scorer replay differs');return jsonb_build_object('status','exact_replay','valuationDigest',p_value,'earned',false);end if;
 perform expansion_assert(o.wire::jsonb->'custody'->'body'=ownership_original_head(p_parent),'ownership scorer stale head');
 insert into valuations values(p_value,p_payload,o.work_id,o.purpose_id,p_payload::jsonb,p_parent);
 return jsonb_build_object('status','valuation_recorded','valuationDigest',p_value,'earned',false);
end $$;

-- The exact family-specific original bindings are checked again at posting;
-- no old reservation is released or new semantic origin inserted. The normal
-- apply_shadow still serializes the pair and enforces latest authorization.
create function lts_automated_points.check_ownership_movement(p_result text,p_authorization text,p_parent text,p_work text,p_purpose text) returns void
language plpgsql security definer set search_path=pg_catalog,lts_automated_points as $$
declare o ownership_revisions;a authorizations; actor text; balance numeric; history numeric; change numeric; d jsonb;
begin
 select * into strict o from ownership_revisions where valuation_digest=p_result;
 select * into strict a from authorizations where id=p_authorization;
 perform require_ownership_binding(p_result,a.evidence_digest,p_parent);
 perform pg_advisory_xact_lock(270320,2);
 perform expansion_assert((o.work_id,o.purpose_id,o.original_movement)=(p_work,p_purpose,p_parent) and a.valuation_digest=p_result and a.previous_movement_digest=p_parent
   and a.coverage='complete' and a.overlap='clear' and a.id=(select x.id from authorizations x where x.valuation_digest=p_result order by x.sequence desc limit 1)
   and exists(select from ownership_revision_authorizations b where b.authorization_id=a.id and b.revision_digest=o.digest)
   and not exists(select from lts_recognition_shadow_control.revoked_authorizations x where x.authorization_id=a.id)
   and a.expires_at>clock_timestamp() and (select count(*) from (select 1 from movements limit 4097) q)<4096,'ownership movement stale, revoked or incomplete');
 -- Deltas came from independently reconstructed exact payloads and receipts.
 for d in select value from jsonb_array_elements(o.wire::jsonb->'result'->'plan'->'deltas') loop
   actor:=d->>'beneficiaryId';change:=(d->>'minorDelta')::numeric;
   select coalesce(sum(delta_minor::numeric),0),coalesce(sum(greatest(delta_minor,0)::numeric),0) into balance,history from movement_deltas where beneficiary_id=actor;
   perform expansion_assert(balance+change between 0 and 9223372036854775807 and history+greatest(change,0)<=9223372036854775807,'ownership integer projection range exceeded');
 end loop;
 perform expansion_assert(a.expires_at>clock_timestamp(),'ownership authorization expired before movement');
end $$;

-- Preserve all inherited implementations, adding only exact-candidate dispatch.
-- The local runner verifies the frozen checkout and every nested migration.
-- Fail installation rather than guessing if any expected function body changes.
do $patch$
declare item record; definition text; anchor text; hook text; sig regprocedure;
begin
 for item in select * from (values
 ('record_valuation(text,text,text)', $h$ if exists(select from ownership_revisions o where o.valuation_digest=claimed_digest) then return stage_ownership_valuation(payload_text,claimed_digest,previous_movement);end if;$h$),
 ('authorize_shadow(text,text,text,text,text,text,timestamp with time zone)', $h$ if exists(select from ownership_revisions o where o.valuation_digest=$2) then perform require_shadow();perform pg_advisory_xact_lock(270304,hashtext($2));perform pg_advisory_xact_lock(270292,hashtext((select o.work_id||chr(31)||o.purpose_id from ownership_revisions o where o.valuation_digest=$2)));perform require_revision_custody();if exists(select from authorizations a join ownership_revision_authorizations b on b.authorization_id=a.id join ownership_revisions o on o.digest=b.revision_digest where a.id=$1 and o.valuation_digest=$2 and (a.valuation_digest,a.evidence_digest,a.coverage,a.overlap,a.previous_movement_digest,a.expires_at) is not distinct from ($2,$3,$4,$5,$6,$7)) then return jsonb_build_object('status','exact_replay','authorizationId',$1,'earned',false);end if;end if;$h$),
 ('check_unified_valuation()', $h$ if exists(select from ownership_revisions o where o.valuation_digest=new.digest) then perform require_revision_custody();perform expansion_assert(exists(select from ownership_revisions o where o.valuation_digest=new.digest and (o.work_id,o.purpose_id,o.payload,o.original_movement)=(new.work_id,new.purpose_id,new.payload,new.previous_movement_digest) and new.facts=new.payload::jsonb and o.wire::jsonb->'custody'->'body'=ownership_original_head(o.original_movement)),'ownership valuation not sealed');return new;end if;$h$),
 ('require_semantic_binding(text,text)', $h$ if exists(select from ownership_revisions o where o.valuation_digest=result_digest) then perform require_ownership_binding(result_digest,accounting_fact,(select v.previous_movement_digest from valuations v where v.digest=result_digest));return;end if;$h$),
 ('pin_expansion_authorization()', $h$ if exists(select from ownership_revisions o where o.valuation_digest=new.valuation_digest) then perform require_ownership_binding(new.valuation_digest,new.evidence_digest,new.previous_movement_digest);return new;end if;$h$),
 ('pin_unified_authorization()', $h$ if exists(select from ownership_revisions o where o.valuation_digest=new.valuation_digest) then perform require_ownership_binding(new.valuation_digest,new.evidence_digest,new.previous_movement_digest);perform expansion_assert(new.coverage='complete' and new.overlap='clear','ownership incomplete authorization');insert into ownership_revision_authorizations select new.id,o.digest from ownership_revisions o where o.valuation_digest=new.valuation_digest;return new;end if;$h$),
 ('check_semantic_movement()', $h$ if exists(select from ownership_revisions o where o.valuation_digest=new.valuation_digest) then perform check_ownership_movement(new.valuation_digest,new.authorization_id,new.previous_movement_digest,new.work_id,new.purpose_id);return new;end if;$h$),
 ('check_general_mathematical_movement()', $h$ if exists(select from ownership_revisions o where o.valuation_digest=new.valuation_digest) then perform check_ownership_movement(new.valuation_digest,new.authorization_id,new.previous_movement_digest,new.work_id,new.purpose_id);return new;end if;$h$),
 ('expansion_fence_incumbent()', $h$ if tg_table_schema='lts_automated_points' and tg_table_name='movements' then if exists(select from ownership_revisions o where o.valuation_digest=new.valuation_digest) then perform check_ownership_movement(new.valuation_digest,new.authorization_id,new.previous_movement_digest,new.work_id,new.purpose_id);return new;end if;end if;$h$),
 ('check_expansion_movement()', $h$ if exists(select from ownership_revisions o where o.valuation_digest=new.valuation_digest) then perform check_ownership_movement(new.valuation_digest,new.authorization_id,new.previous_movement_digest,new.work_id,new.purpose_id);return new;end if;$h$),
 ('check_unified_movement()', $h$ if exists(select from ownership_revisions o where o.valuation_digest=new.valuation_digest) then perform check_ownership_movement(new.valuation_digest,new.authorization_id,new.previous_movement_digest,new.work_id,new.purpose_id);return new;end if;$h$)
 ) t(signature,code) loop
  sig:=to_regprocedure('lts_automated_points.'||item.signature);perform lts_automated_points.expansion_assert(sig is not null,'ownership missing dispatch function: '||item.signature);
  definition:=pg_get_functiondef(sig);anchor:=E'\nbegin\n';hook:=item.code;
  perform lts_automated_points.expansion_assert((length(definition)-length(replace(definition,anchor,'')))/length(anchor)=1,'ownership changed dispatch anchor: '||item.signature);
  execute replace(definition,anchor,anchor||hook||E'\n');
 end loop;
 -- A pending ownership reservation and an expansion economic revision may
 -- never reserve the same predecessor. Both use the same pair lock first.
 definition:=pg_get_functiondef('lts_automated_points.register_expansion_revision(text,text)'::regprocedure);
 anchor:=$a$  perform pg_advisory_xact_lock(270292,hashtext(work_key||chr(31)||'expanded-recognition-shadow'));$a$;
 perform lts_automated_points.expansion_assert((length(definition)-length(replace(definition,anchor,'')))/length(anchor)=1,'ownership changed expansion predecessor lock');
 execute replace(definition,anchor,anchor||E'\n'||$h$  perform expansion_assert(not exists(select from ownership_revisions o where o.work_id=work_key),'ownership predecessor already reserved');$h$);
 -- Rotation after a reserved ownership correction is explicitly unqualified.
 -- Check only AFTER acquiring the exclusive custody lock to close the race.
 for item in select * from (values ('activate_overlap_successor(text,text,text,text,text,text,text,text,text)'),('begin_unified_rotation(text)')) t(signature) loop
  sig:=to_regprocedure('lts_automated_points.'||item.signature);perform lts_automated_points.expansion_assert(sig is not null,'ownership missing rotation function');
  definition:=pg_get_functiondef(sig);anchor:='perform pg_advisory_xact_lock(270311,0);perform require_mathematical_custody();';
  perform lts_automated_points.expansion_assert((length(definition)-length(replace(definition,anchor,'')))/length(anchor)=1,'ownership changed rotation lock anchor');
  execute replace(definition,anchor,anchor||E'\n'||$h$ perform expansion_assert(not exists(select from ownership_revisions),'ownership correction rotation not qualified');$h$);
 end loop;
end $patch$;

alter function lts_automated_points.strict_journal_digest() rename to strict_journal_digest_without_ownership;
create function lts_automated_points.strict_journal_digest() returns jsonb
language plpgsql stable security definer set search_path=pg_catalog,lts_automated_points set timezone='UTC' as $$
declare checkpoint_doc jsonb:=strict_journal_digest_without_ownership();source_table regclass;row_count bigint;table_hash text;pin_doc jsonb:='{}'::jsonb;
begin
 foreach source_table in array array['ownership_revisions','ownership_revision_authorizations']::regclass[] loop
 execute format($query$ select count(*),math_hash(coalesce(string_agg(h,'' order by h collate "C"),'')) from (select math_hash(to_jsonb(row_data)::text) h from %s row_data limit 4097) bounded $query$,source_table) into row_count,table_hash;
 perform expansion_assert(row_count<=4096,'ownership restore local bound');pin_doc:=pin_doc||jsonb_build_object(source_table::text,jsonb_build_array(row_count,table_hash));
 end loop;
 return checkpoint_doc||jsonb_build_object('journalDigest',math_hash((checkpoint_doc->>'journalDigest')||':'||pin_doc::text));
end $$;
revoke all on function lts_automated_points.block_ownership_rehearsal_publication(),lts_automated_points.ownership_original_head(text),lts_automated_points.ownership_entitlement(text,text,text),lts_automated_points.ownership_allocations(text,text,bigint,jsonb),lts_automated_points.ownership_wire(text,text,jsonb),lts_automated_points.register_ownership_revision(text,text),lts_automated_points.require_ownership_binding(text,text,text),lts_automated_points.stage_ownership_valuation(text,text,text),lts_automated_points.check_ownership_movement(text,text,text,text,text),lts_automated_points.strict_journal_digest() from public;
grant execute on function lts_automated_points.register_ownership_revision(text,text) to lts_recognition_shadow_custodian;
commit;
