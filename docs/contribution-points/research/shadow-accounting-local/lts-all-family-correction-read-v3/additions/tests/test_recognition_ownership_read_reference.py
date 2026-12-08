"""Independent read rehearsal regressions; no database or publication."""
from copy import deepcopy
from pathlib import Path
import re,subprocess,sys,unittest
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts/recognition-expansion'))
import journal_reconcile as jr
import ownership_read_reconcile as rr
from ownership_read_test_protocol import pending_corrections,primary_error,require_error
import test_recognition_ownership_writer_reference as writer

class OwnershipReadReference(unittest.TestCase):
 @classmethod
 def setUpClass(cls):
  source=writer.OwnershipWriterReference;source.setUpClass();cls.after=deepcopy(source.after);cls.registry=deepcopy(source.registry);cls.bindings=deepcopy(source.bindings)
  cls.entries=[x['entry'] for x in cls.after['reserved_entries']]
  # The small independent fixture does not carry the full priority selection.
  # Add explicitly synthetic target metadata here, never in the live test.
  for i,e in enumerate(cls.entries):e['selection']={'targetId':f'fixture-target-{i}'}
  cls.expected={x['head']['originalValuationDigest']:{'payload':x['originalWire'],'accountingDigest':next(e['accountingDigest'] for e in cls.entries if e['workId']==w)} for w,x in source.opening['items'].items()}
  for out in cls.after['outbox']:out['recorded_at']='2026-12-07T10:00:00+02:00'
  cls.checkpoint=jr.digest('synthetic private checkpoint');cls.snapshot=cls.build()
 @classmethod
 def build(cls,after=None,registry=None,bindings=None,entries=None):
  return rr.expected_snapshot(cls.entries if entries is None else entries,cls.expected,cls.after if after is None else after,cls.registry if registry is None else registry,cls.bindings if bindings is None else bindings,cls.checkpoint)
 def reject_export(self,key,change,reason):
  bad=deepcopy(self.after);change(bad[key])
  with self.assertRaisesRegex(ValueError,reason):self.build(after=bad)
 def reject_candidate(self,change):
  bad=deepcopy(self.snapshot);change(bad)
  with self.assertRaisesRegex(ValueError,'private read differs'):rr.verify_candidate(bad,self.snapshot)
 def test_exact_four_families(self):
  self.assertEqual(len(self.snapshot['records']),4);self.assertEqual(self.snapshot['totalMinor'],1200);self.assertEqual(self.snapshot['balances'],{'github:303':600,'github:404':600});self.assertTrue(all(r['status']=='corrected' and len(r['history'])==2 for r in self.snapshot['records']));self.assertFalse(self.snapshot['earned']);self.assertFalse(self.snapshot['publicationAuthorized']);self.assertEqual(rr.verify_candidate(self.snapshot,self.build()),self.snapshot)
 def test_former_owner_historical_not_current(self):
  self.assertEqual(rr.scoped_records(self.snapshot,current_actor='github:101'),[]);self.assertEqual(len(rr.scoped_records(self.snapshot,historical_actor='github:101')),4)
 def test_current_owner(self):
  self.assertEqual(len(rr.scoped_records(self.snapshot,current_actor='github:303')),4);self.assertEqual(rr.scoped_records(self.snapshot,current_actor='github:999'),[])
 def test_target_and_work_scope(self):
  r=self.snapshot['records'][0];self.assertEqual(rr.scoped_records(self.snapshot,work=r['workId']),[r]);self.assertEqual(rr.scoped_records(self.snapshot,target=r['targetId']),[r]);self.assertEqual(rr.scoped_records(self.snapshot,work='absent'),[])
 def test_scope_ambiguity(self):
  with self.assertRaisesRegex(ValueError,'ambiguous'):rr.scoped_records(self.snapshot,current_actor='github:101',historical_actor='github:101')
 def test_stale_original_as_current(self):self.reject_candidate(lambda x:x['records'][0].update(current=x['records'][0]['history'][0]['valuation']))
 def test_forged_history(self):self.reject_candidate(lambda x:x['records'][0]['history'][0]['valuation']['allocations'][0].update(beneficiaryId='github:999'))
 def test_missing_record(self):self.reject_candidate(lambda x:x['records'].pop())
 def test_duplicate_record(self):self.reject_candidate(lambda x:x['records'].append(x['records'][0]))
 def test_authority_forgery(self):self.reject_candidate(lambda x:x.update(publicationAuthorized=True))
 def test_earned_boolean_forgery(self):self.reject_candidate(lambda x:x.update(earned=0))
 def test_cut_forgery(self):self.reject_candidate(lambda x:x.update(activeCut='0'*64))
 def test_stale_checkpoint(self):self.reject_candidate(lambda x:x.update(journalDigest='0'*64))
 def test_pending_revision(self):
  with self.assertRaisesRegex(ValueError,'pending or unbound'):self.build(registry=self.registry[:-1])
 def test_unprojected(self):self.reject_export('outbox',lambda x:x[-1].update(projected_at=None),'unprojected')
 def test_changed_projection_total(self):self.reject_export('totals',lambda x:x[0].update(amount_minor=999),'projection totals')
 def test_changed_projection_activity(self):self.reject_export('activity',lambda x:x[-1].update(delta_minor=0),'projection activity')
 def test_wrong_authorization(self):
  with self.assertRaisesRegex(ValueError,'correction authorization'):self.build(bindings=self.bindings[:-1])
 def test_wrong_target(self):self.reject_candidate(lambda x:x['records'][0].update(targetId='some-other-target'))
 def test_original_time_is_utc(self):self.assertTrue(all(r['capturedAt']=='2026-12-07T08:00:00Z' for r in self.snapshot['records']))

 def test_missing_projection_activity(self):self.reject_export('activity',lambda x:x.pop(),'projection activity')
 def test_extra_projection_activity(self):
  def append(rows):rows.append({**rows[0],'beneficiary_id':'github:999999999999999999'})
  self.reject_export('activity',append,'projection activity')

class OwnershipReadSQLNamespace(unittest.TestCase):
 """Targeted lexical guard for the migration's direct table aliases.
 Not a PL/pgSQL parser or a replacement for actual PostgreSQL execution.
 """
 @classmethod
 def setUpClass(cls):
  cls.sql=(ROOT/'supabase/pending-review/057_recognition_ownership_read_rehearsal.sql').read_text()
 @staticmethod
 def collisions(sql):
  body=sql.split('create function lts_automated_points.ownership_read_rehearsal(',1)[1]
  declarations=body.split('\ndeclare\n',1)[1].split('\nbegin\n',1)[0]
  names={match.group(1).lower() for match in re.finditer(r'(?:^|;)\s*([a-zA-Z_][a-zA-Z_0-9]*)\s+',declarations,re.M)}
  # This is scoped to direct table references in this exact function.
  aliases={match.group(1).lower() for match in re.finditer(r'\b(?:from|join)\s+[a-zA-Z_][a-zA-Z_0-9.]*\s+(?:as\s+)?([a-zA-Z_][a-zA-Z_0-9]*)\b',body,re.I)}
  if not {'m','n','v','next_v','r','out_row','record_count'}<=names or not {'journal_delta','z'}<=aliases:
   raise AssertionError('namespace guard did not inspect expected SQL')
  return names&aliases
 def test_strict_conflict_policy_and_distinct_table_aliases(self):
  self.assertIn('\n#variable_conflict error\ndeclare\n',self.sql)
  self.assertEqual(self.collisions(self.sql),set())
 def test_original_alias_collision_detected(self):
  mutated=re.sub(r'\bjournal_movement\b','m',self.sql)
  self.assertIn('m',self.collisions(mutated))

class OwnershipReadTestProtocol(unittest.TestCase):
 """Independent checks of the corrected live-test protocol, not SQL execution."""
 def window(self):
  cut='a'*64
  movements=[{'sequence':i,'digest':str(i),'previous_movement_digest':None if i<=52 else str(i-52)} for i in range(1,57)]
  outbox=[{'movement_sequence':m['sequence'],'movement_digest':m['digest'],'projected_at':'complete' if m['sequence']<=52 else None} for m in movements]
  return cut,{'active_cut':cut,'movements':movements,'outbox':outbox}
 def test_natural_pending_window(self):
  cut,export=self.window();self.assertEqual(pending_corrections(export,cut),{(i,str(i)) for i in range(53,57)})
 def test_reject_original_gap_instead_of_correction(self):
  cut,export=self.window();export['outbox'][0]['projected_at']=None;export['outbox'][-1]['projected_at']='complete'
  with self.assertRaisesRegex(ValueError,'exact unprojected'):pending_corrections(export,cut)
 def test_reject_missing_duplicate_or_mismatched_outbox(self):
  for mutation in ('missing','duplicate','wrong_digest'):
   with self.subTest(mutation=mutation):
    cut,export=self.window()
    if mutation=='missing':export['outbox'].pop()
    elif mutation=='duplicate':export['outbox'][-1]=export['outbox'][0].copy()
    else:export['outbox'][-1]['movement_digest']='wrong'
    with self.assertRaisesRegex(ValueError,'exact unprojected'):pending_corrections(export,cut)
 def test_reject_already_projected_or_stale_cut(self):
  cut,export=self.window()
  with self.assertRaisesRegex(ValueError,'exact unprojected'):pending_corrections(export,'b'*64)
  for row in export['outbox']:row['projected_at']='complete'
  with self.assertRaisesRegex(ValueError,'exact unprojected'):pending_corrections(export,cut)
 def test_primary_error_ignores_sql_context(self):
  msg='ownership read incomplete or unsupported journal'
  self.assertEqual(primary_error('ERROR:  '+msg+'\nCONTEXT:  PL/pgSQL function ...'),'ownership read incomplete or unsupported journal')
  self.assertEqual(primary_error('psql:/tmp/test.sql:10: ERROR:  '+msg+'\nCONTEXT: SQL statement'),'ownership read incomplete or unsupported journal')
  actual='completed projection membership is immutable'
  self.assertEqual(primary_error(f"ERROR:  {actual}\nCONTEXT: SQL statement 'select {msg}'"),actual)
 def test_exact_error_assertion_rejects_wrong_layer_and_success(self):
  expected='ownership read incomplete or unsupported journal'
  def raises(message):
   def run():raise subprocess.CalledProcessError(1,['psql'],stderr=message)
   return run
  require_error(self,raises('ERROR:  '+expected),expected)
  for text in ('ERROR:  completed projection membership is immutable','ERROR:  permission denied for table outbox','ERROR:  column reference is ambiguous'):
   with self.assertRaises(AssertionError):require_error(self,raises(text+'\nCONTEXT: '+expected),expected)
  with self.assertRaises(AssertionError):require_error(self,lambda:None,expected)
  for text in ('CONTEXT: '+expected,'ERROR:  first\nERROR:  second'):
   with self.assertRaisesRegex(ValueError,'exactly one'):primary_error(text)

if __name__=='__main__':unittest.main(verbosity=2)
