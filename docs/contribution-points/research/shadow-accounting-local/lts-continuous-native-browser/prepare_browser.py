"""Hash-pinned, scratch-only hooks into the qualified overlap fixture and native launcher."""
from pathlib import Path
import hashlib
import shutil

FIXTURE='tests/test_recognition_overlap_postgres.py'
FIXTURE_SHA='eba3b582e717aac88142a94b2bb8036e2376b2c557a091bb080c0a7f3c2c0d15'

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def replace(s,old,new):
    if s.count(old)!=1:raise ValueError('Expected unique browser preparation anchor: '+old[:100])
    return s.replace(old,new,1)

def hook_fixture(s):
    # All original test assertions and the exact database operations remain.
    s=replace(s,'  publish(49,18830)', '''  opening_reader=publish(49,18830)
  observer=getattr(self,'native_stage_observer',None)
  all_ids=sorted({e['workId'] for cut in cuts for e in rows(cut)})
  def observe(reader):
   if observer is not None:
    x=export(db);audit=orc.verify_overlap(chain,pin_chain,expected,x,marginal)
    observed=[record_map[d] for d in sorted({r['valuation_digest'] for r in x['movements']})]
    observer(reader,pub,observed,audit,all_ids)
  observe(opening_reader)''')
    s=replace(s,'self.assertEqual(self.project(db),1);publish(50,19130)','self.assertEqual(self.project(db),1);successor_reader=publish(50,19130);observe(successor_reader)')
    s=replace(s,'reader=publish(52,20130);self.assertEqual(len({record[\'category\'][\'id\'] for record in record_map.values()}),50)',"reader=publish(52,20130);self.assertEqual(len({record['category']['id'] for record in record_map.values()}),50);observe(reader)")
    s=replace(s,"  print('Actual overlapping native read: 49 -> 50 -> 52 movements; 201.30 hypothetical points; no earned points.',flush=True)",'''  withdrawal_observer=getattr(self,'native_withdraw_observer',None)
  if withdrawal_observer is not None:withdrawal_observer(reader)
  print('Actual overlapping native read: 49 -> 50 -> 52 movements; 201.30 hypothetical points; no earned points.',flush=True)''')
    # Random private token for the live process instead of the deterministic direct-reader unit-test token.
    s=replace(s,"pin_chain=[pins[0]];token='a'*64","pin_chain=[pins[0]];token=__import__('secrets').token_hex(32) if getattr(self,'native_stage_observer',None) is not None else 'a'*64")
    return s

def hook_launcher(s):
    # The archived scratch checkout has a small, selected tests tree. Include
    # that entire tree for the live fixture's transitive imports.
    start='app components lib scripts types worker public content supabase/pending-review tests/certificate-fixture.mjs '
    end='  tools/prooflen.py package.json package-lock.json tsconfig.json vite.config.ts next.config.mjs cloudflare.config.ts'
    if s.count(start)!=1 or s.count(end)!=1:raise ValueError('Unexpected frozen launcher archive path list')
    left=s.index(start);right=s.index(end,left)
    s=s[:left]+'app components lib scripts types worker public content supabase/pending-review tests \\\n'+s[right:]
    s=replace(s,'  token_path="$scratch/reader-token"','  : "${LTS_CONTINUOUS_CONTROL_DIR:?Set the private browser control directory}"\n  token_path="$scratch/reader-token"')
    s=replace(s,'/usr/bin/env -i PATH=/usr/bin:/bin LTS_EXPANSION_NATIVE="${LTS_EXPANSION_NATIVE:-0}" "$python_bin" -B "$harness/review_service.py"','/usr/bin/env -i PATH=/usr/bin:/bin "$python_bin" -B "$harness/continuous_browser_service.py"')
    s=replace(s,'--pg-bin "$CPV1_PG_BINDIR" --node "$node_bin")','--pg-bin "$CPV1_PG_BINDIR" --node "$node_bin" --control-dir "$LTS_CONTINUOUS_CONTROL_DIR")')
    # Bounded initial publication includes 51 reservations and 49 journal moves.
    s=replace(s,'if [ "$attempt" -ge 240 ] || ! kill -0 "$reader_pid"','if [ "$attempt" -ge 600 ] || ! kill -0 "$reader_pid"')
    return s

def prepare(root,package):
    root=Path(root);package=Path(package)
    fixture=root/FIXTURE
    if sha(fixture)!=FIXTURE_SHA:raise ValueError('Qualified overlap fixture changed before browser preparation')
    fixture.write_text(hook_fixture(fixture.read_text()))
    launcher=root/'scripts/recognition-integration/launch.sh';launcher.write_text(hook_launcher(launcher.read_text()))
    for src in sorted((package/'additions').rglob('*')):
        if src.is_file():
            dst=root/src.relative_to(package/'additions');dst.parent.mkdir(parents=True,exist_ok=True)
            if dst.exists():raise ValueError('Unexpected existing browser addition: '+str(dst))
            shutil.copyfile(src,dst)
