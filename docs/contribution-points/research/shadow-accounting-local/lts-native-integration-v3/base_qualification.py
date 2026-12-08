#!/usr/bin/env python3
"""Run the frozen LTS expansion qualification in a fresh local archive.

Uses only an existing local Git object store, Node 22, Python 3.11+ and local
PostgreSQL 16 binaries. No checkout changes, package installation, network
fetch, hosted services or existing database connection. Exit 0 means the
focused tests actually ran and passed; 2 means blocked; 1 means failure.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
import time

BASE = '7b89561ebeec8b0fd1d224c8a0363128371f9de8'
HERE = Path(__file__).resolve().parent
PATCH_NAME = 'lts-recognition-journal-qualification.patch'
# These are frozen code dependencies, not mathematical submission histories.
ARCHIVE_PATHS = ('lib/recognition', 'scripts/recognition-accounting',
                 'scripts/recognition-remediation', 'scripts/recognition-qualification',
                 'scripts/recognition-trc1', 'supabase/pending-review', 'tools/prooflen.py')
PINNED = {
    'lib/recognition/processing/processor.mjs': '1627b52b1b79d72b50f79d27ab5e616ef9fb87d6',
    'lib/recognition/processing/evidence.mjs': '7fc5a9d7905f6d6fba8186d7c3e9759d4cc45d40',
    'lib/recognition/processing/cut.mjs': 'ba93bb1e5d5c7f1da2880ccc6fbc3d29104123e9',
    'scripts/recognition-accounting/shadow_publication.py': '9b620ca4668507c3aba118298dcfe11330700223',
    'scripts/recognition-remediation/publication_reconcile.py': '0d6a5aa0903e71ce8716b3d5dbc96b7976d464e0',
    'scripts/recognition-qualification/reconcile.py': 'a8170c8f993d40764ee2a82806e1f32ad4a1d609',
    'scripts/recognition-trc1/publication_reconcile.py': '5482f232e9208810d0852043d73ab22aaa809844',
    'supabase/pending-review/029_contribution_points_v1.sql': '4b2d1e6a328afdb0e2addc84429290f6c512cca5',
    'supabase/pending-review/030_automated_contribution_points_shadow.sql': '432d08444f9f8855eac04004419f0db42ba42851',
    'supabase/pending-review/031_recognition_projection_qualification.sql': '09b0ad20262da94de75810585f4787c0cc4fb7f8',
    'supabase/pending-review/032_recognition_qualification_stop_controls.sql': '62f7f283e22f1bef0f5bcf21f073318c51bf90fd',
    'supabase/pending-review/035_recognition_shadow_release_recheck.sql': '2592f0fffbbb16f9c30c351b1dbba75b0a7cad7d',
    'supabase/pending-review/037_recognition_unsettled_authorization_recovery.sql': 'ca4ace0a8b3df8a79f6472b3c9e34144ead9c51a',
    'supabase/pending-review/038_recognition_semantic_writer_shadow.sql': 'e129165b8b986348ee7648647b48915b649ca666',
    'supabase/pending-review/040_recognition_semantic_duplicates_shadow.sql': '3572a77a4ce0ea1679fcd4fb6b31773a44b9a87e',
    'supabase/pending-review/041_recognition_mixed_policy_publication_shadow.sql': '376c51f15bbc4c88e2bd16d785603dde5e0f76c0',
    'supabase/pending-review/042_recognition_checkpoint_restore_shadow.sql': '29efb606cb1580ac0a7e6a4fb177c7840a534907',
    'supabase/pending-review/043_recognition_mathematical_journal_shadow.sql': '804ada466b4fdda7e50f5a282861f24ec7fee7d9',
    'supabase/pending-review/045_recognition_general_mathematical_policy_shadow.sql': 'd3e74c61367f2d9ccb5fb4dfb684c8e5a5c8efd9',
}
PG_TOOLS = ('postgres', 'initdb', 'pg_ctl', 'createdb', 'psql', 'pg_dump', 'pg_restore')
EXPECTED = {'node': 243, 'reference': 21, 'postgres': 12}


class Blocked(RuntimeError):
    pass


def clean_env():
    # Deliberately omit database URLs, PG*, git credentials and NODE_OPTIONS.
    env = {k: os.environ[k] for k in ('PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'SYSTEMROOT') if k in os.environ}
    env.update(LC_ALL='C', PYTHONDONTWRITEBYTECODE='1', GIT_NO_LAZY_FETCH='1',
               GIT_ALLOW_PROTOCOL='', GIT_TERMINAL_PROMPT='0', GIT_CONFIG_NOSYSTEM='1',
               GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_COUNT='0', PGCONNECT_TIMEOUT='2',
               PGPASSFILE=os.devnull)
    return env


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def blob_hash(data):
    return hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()


def invoke(argv, *, env, cwd=None, timeout=30):
    return subprocess.run(list(map(str, argv)), cwd=cwd, env=env, text=True,
                          capture_output=True, check=True, timeout=timeout).stdout.strip()


def find_pg16(explicit, env):
    candidates = []
    if explicit:
        candidates.append(Path(explicit).expanduser())
    else:
        if os.environ.get('CPV1_PG_BINDIR'):
            candidates.append(Path(os.environ['CPV1_PG_BINDIR']).expanduser())
        candidates.extend(map(Path, ['/opt/homebrew/opt/postgresql@16/bin',
                                     '/usr/local/opt/postgresql@16/bin',
                                     '/usr/lib/postgresql/16/bin',
                                     '/Library/PostgreSQL/16/bin',
                                     '/opt/local/lib/postgresql16/bin']))
        postgres = shutil.which('postgres', path=env.get('PATH'))
        if postgres:
            candidates.append(Path(postgres).parent)
        pg_config = shutil.which('pg_config', path=env.get('PATH'))
        if pg_config:
            try:
                candidates.append(Path(invoke([pg_config, '--bindir'], env=env)))
            except (OSError, subprocess.SubprocessError):
                pass
    for candidate in candidates:
        if not all((candidate/t).is_file() and os.access(candidate/t, os.X_OK) for t in PG_TOOLS):
            continue
        try:
            version = invoke([candidate/'postgres', '--version'], env=env)
            if not re.match(r'^postgres \(PostgreSQL\) 16(?:\.|\s|$)', version):
                continue
            # Avoid a mixed-major client path, e.g. symlinks to Homebrew's default version.
            if not all(re.search(r'\(PostgreSQL\) 16(?:\.|\s|$)', invoke([candidate/t, '--version'], env=env)) for t in PG_TOOLS):
                continue
            return candidate.resolve(), version
        except (OSError, subprocess.SubprocessError):
            continue
    raise Blocked('No complete existing PostgreSQL 16 bin directory. Use --pg-bin or CPV1_PG_BINDIR.')


def safe_extract(archive, destination):
    """No links, devices, traversal or overwrite outside a fresh scratch tree."""
    seen = set(); count = 0; size = 0
    with tarfile.open(archive, 'r:') as tar:
        for member in tar:
            name = PurePosixPath(member.name)
            if name.is_absolute() or '..' in name.parts or not name.parts:
                raise Blocked('Unsafe path in local Git archive')
            if member.isdir():
                (destination.joinpath(*name.parts)).mkdir(parents=True, exist_ok=True)
                continue
            if not member.isfile() or member.name in seen:
                raise Blocked('Unexpected link, special file or repeated member in local Git archive')
            seen.add(member.name); count += 1; size += member.size
            if count > 30000 or size > 200*1024*1024:
                raise Blocked('Focused source archive exceeded the local qualification bound')
            target = destination.joinpath(*name.parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            with tar.extractfile(member) as source, target.open('xb') as output:
                shutil.copyfileobj(source, output)
            target.chmod(0o700 if member.mode & 0o100 else 0o600)
    return {'files': count, 'bytes': size}


def archive_frozen(repo, scratch, patch, env):
    git = shutil.which('git', path=env.get('PATH'))
    if not git:
        raise Blocked('Git executable not found')
    git_cmd = [git, '--no-replace-objects', '-c', 'protocol.allow=never', '-C', str(repo)]
    try:
        oid = invoke(git_cmd+['rev-parse', '--verify', BASE+'^{commit}'], env=env)
        if oid != BASE:
            raise Blocked('Frozen source revision mismatch')
        archive = scratch/'source.tar'
        subprocess.run(git_cmd+['archive', '--format=tar', '-o', str(archive), BASE, '--', *ARCHIVE_PATHS],
                       env=env, check=True, capture_output=True, timeout=120)
    except (OSError, subprocess.SubprocessError) as exc:
        raise Blocked('Frozen source objects are not locally available; no network fetch attempted') from exc
    dest = scratch/'src'; dest.mkdir(mode=0o700)
    stats = safe_extract(archive, dest); archive.unlink()
    # Verify every archived code file against its exact frozen Git tree blob,
    # not just the separately reviewed critical hashes. This catches export
    # substitutions, omitted dependencies, symlinks and unexpected extras.
    raw_tree = subprocess.run(git_cmd+['ls-tree','-r','-z',BASE,'--',*ARCHIVE_PATHS],
                              env=env,check=True,capture_output=True,timeout=60).stdout
    tree_files={}
    for record in raw_tree.split(b'\0'):
        if not record: continue
        meta,name=record.split(b'\t',1)
        mode,kind,oid=meta.decode('ascii').split(' ')
        path=name.decode('utf-8')
        if kind!='blob' or mode not in ('100644','100755') or path in tree_files:
            raise Blocked('Unexpected file type in selected frozen source tree')
        tree_files[path]=oid
    actual_paths={f.relative_to(dest).as_posix() for f in dest.rglob('*') if f.is_file()}
    if actual_paths!=set(tree_files):
        raise Blocked('Frozen archive membership differs from the exact selected Git tree')
    for path,oid in tree_files.items():
        if blob_hash((dest/path).read_bytes())!=oid:
            raise Blocked(f'Frozen archive blob mismatch: {path}')
    stats['all_archived_blobs_verified']=len(tree_files)
    for path, digest in PINNED.items():
        try:
            actual = blob_hash((dest/path).read_bytes())
        except FileNotFoundError as exc:
            raise Blocked(f'Missing exact frozen dependency: {path}') from exc
        if actual != digest:
            raise Blocked(f'Frozen blob mismatch: {path}')
    # Outside the original repo; git apply is deliberately not --index or --3way.
    try:
        invoke([git, 'apply', '--check', patch], cwd=dest, env=env, timeout=60)
        invoke([git, 'apply', patch], cwd=dest, env=env, timeout=60)
    except (OSError, subprocess.SubprocessError) as exc:
        detail = getattr(exc, 'stderr', '') or str(exc)
        raise Blocked('Cumulative patch does not apply to the pinned source: '+detail[-1000:]) from exc
    return dest, {**stats, 'pinned_blobs_verified': len(PINNED)}


def parse_counts(kind, text, code):
    if kind == 'node':
        fields = {}
        for key in ('tests', 'pass', 'fail', 'cancelled', 'skipped', 'todo'):
            values = re.findall(rf'^# {key} (\d+)\s*$', text, flags=re.MULTILINE)
            if len(values) != 1:
                return {'status': 'FAIL', 'reason': 'Missing or ambiguous TAP summary', 'exit_code': code}
            fields[key] = int(values[0])
        passed = code == 0 and fields['tests'] == fields['pass'] == EXPECTED[kind] and all(fields[k] == 0 for k in ('fail','cancelled','skipped','todo'))
        return {'status': 'PASS' if passed else 'FAIL', 'exit_code': code, **fields}
    counts = re.findall(r'^Ran (\d+) tests? in [0-9.]+s\s*$', text, flags=re.MULTILINE)
    ran = int(counts[0]) if len(counts) == 1 else 0
    # unittest's bare OK is required. OK (skipped=n) is not qualification.
    passed = code == 0 and ran == EXPECTED[kind] and re.search(r'^OK\s*$', text, flags=re.MULTILINE) is not None and not re.search(r'^OK\s*\(', text, flags=re.MULTILINE)
    return {'status': 'PASS' if passed else 'FAIL', 'exit_code': code, 'tests': ran,
            'expected_tests': EXPECTED[kind]}


def run_phase(kind, argv, root, env, output):
    log = output/(kind+'.log')
    print(f'Running {kind} qualification; log: {log}', flush=True)
    started = time.monotonic()
    with log.open('w', encoding='utf-8') as file:
        proc = subprocess.Popen(list(map(str,argv)), cwd=root, env=env, stdout=file, stderr=subprocess.STDOUT,
                                start_new_session=True)
        try:
            code = proc.wait()
        except KeyboardInterrupt:
            # Interrupt only this child group. The caller cleans up private clusters.
            try:
                os.killpg(proc.pid, signal.SIGINT)
                proc.wait(timeout=15)
            except (ProcessLookupError, subprocess.TimeoutExpired):
                try:
                    os.killpg(proc.pid, signal.SIGTERM)
                    proc.wait(timeout=10)
                except ProcessLookupError:
                    pass
                except subprocess.TimeoutExpired:
                    os.killpg(proc.pid, signal.SIGKILL)
                    proc.wait()
            raise
    result = parse_counts(kind, log.read_text(encoding='utf-8',errors='replace'), code)
    result.update(seconds=round(time.monotonic()-started, 3), log=log.name, log_sha256=sha256(log))
    print(json.dumps(result, sort_keys=True), flush=True)
    return result


def cleanup_private_clusters(pg, scratch, env):
    # Never run pg_ctl on an existing user cluster. This root was created by
    # us, is private, and only the disposable test harness writes below it.
    if not pg or not scratch.exists():
        return []
    failures=[]
    for data in scratch.glob('e-pg-*/pg/database'):
        if data.is_symlink() or not data.resolve().is_relative_to(scratch.resolve()):
            failures.append('Unexpected cluster path; refused cleanup'); continue
        if not (data/'postmaster.pid').exists():
            continue
        try:
            invoke([pg/'pg_ctl', '-D', data, '-m', 'immediate', '-w', 'stop'], env=env, timeout=30)
        except (OSError, subprocess.SubprocessError) as exc:
            failures.append(f'Could not stop private cluster {data.name}: {type(exc).__name__}')
    return failures


def main(argv=None):
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', default='.', help='Path to existing local open-math-agents clone (default: current directory)')
    parser.add_argument('--pg-bin', help='Existing PostgreSQL 16 bin directory; auto-detected if omitted')
    parser.add_argument('--output', type=Path, help='Fresh directory for result.json and logs (default: next to this runner)')
    parser.add_argument('--offline-only', action='store_true', help='Run actual-source offline tests only; PostgreSQL remains NOT_RUN')
    args=parser.parse_args(argv)
    now=dt.datetime.now(dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ')
    output=(args.output or HERE/('qualification-results-'+now)).expanduser().resolve()
    output.mkdir(mode=0o700,parents=True,exist_ok=False)
    result={'base_revision':BASE,'started_utc':now,'overall':'BLOCKED','earned':False,
            'production_qualified':False,'phases':{k:{'status':'NOT_RUN'} for k in EXPECTED}}
    env=clean_env(); pg=None; scratch=None; code=2; preserve_scratch=False
    try:
        if sys.version_info<(3,11): raise Blocked('Python 3.11 or newer is required')
        patch=HERE/PATCH_NAME; manifest=json.loads((HERE/'package-manifest.json').read_text())
        result['patch_sha256']=sha256(patch)
        if result['patch_sha256']!=manifest['patch_sha256'] or manifest['base_revision']!=BASE:
            raise Blocked('Package manifest or patch digest mismatch')
        node=shutil.which('node',path=env.get('PATH'))
        if not node: raise Blocked('Node 22 executable not found')
        result['node_version']=invoke([node,'--version'],env=env)
        if not result['node_version'].startswith('v22.'):
            raise Blocked('The frozen qualification requires Node 22')
        invoke([node,'-e','require("node:sqlite")'],env=env)
        try:
            pg, result['postgres_version']=find_pg16(args.pg_bin,env)
        except Blocked as exc:
            result['postgres_preflight']=str(exc)
        if os.getuid()==0:
            result['postgres_preflight']='; '.join(filter(None,[result.get('postgres_preflight'), 'PostgreSQL initdb requires a normal non-root local account']))
            pg=None
        # Short private paths also avoid macOS Unix socket path length issues.
        scratch=Path(tempfile.mkdtemp(prefix='lts-q-',dir='/tmp')).resolve()
        pg_scratch=scratch/'pg';pg_scratch.mkdir(mode=0o700)
        root, stats=archive_frozen(Path(args.repo).expanduser().resolve(),scratch,patch.resolve(),env)
        result['source_archive']=stats
        env['LTS_EXPANSION_PG_SCRATCH']=str(pg_scratch)
        result['phases']['node']=run_phase('node',[node,'--test','tests/recognition-expansion.test.mjs','tests/recognition-expansion-processing.test.mjs'],root,env,output)
        if result['phases']['node']['status']!='PASS': raise RuntimeError('Actual-source Node regressions failed')
        result['phases']['reference']=run_phase('reference',[sys.executable,'-B','tests/test_recognition_expansion_journal_reference.py'],root,env,output)
        if result['phases']['reference']['status']!='PASS': raise RuntimeError('Independent arithmetic/reference tests failed')
        if args.offline_only or pg is None:
            raise Blocked('PostgreSQL qualification not executed: '+('offline-only requested' if args.offline_only else result.get('postgres_preflight','runtime unavailable')))
        env['CPV1_PG_BINDIR']=str(pg)
        result['phases']['postgres']=run_phase('postgres',[sys.executable,'-B','tests/test_recognition_expansion_postgres.py'],root,env,output)
        if result['phases']['postgres']['status']!='PASS': raise RuntimeError('PostgreSQL qualification failed; inspect postgres.log')
        result['overall']='PASS';code=0
    except Blocked as exc:
        result['overall']='BLOCKED';result['reason']=str(exc);code=2
    except KeyboardInterrupt:
        result['overall']='INTERRUPTED';result['reason']='User interrupted local qualification';code=1
    except Exception as exc:
        result['overall']='FAIL';result['reason']=f'{type(exc).__name__}: {exc}';code=1
    finally:
        if scratch is not None:
            failures=cleanup_private_clusters(pg,scratch/'pg',env)
            if failures:
                result['overall']='FAIL';result['cleanup_failures']=failures
                result['private_scratch_to_inspect']=str(scratch);preserve_scratch=True;code=1
            if not preserve_scratch:
                shutil.rmtree(scratch)
        result['finished_utc']=dt.datetime.now(dt.timezone.utc).isoformat()
        (output/'result.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
        print(json.dumps(result,indent=2,sort_keys=True));print('Evidence directory:',output)
    return code


if __name__=='__main__':
    raise SystemExit(main())
