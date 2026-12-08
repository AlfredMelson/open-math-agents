#!/usr/bin/env python3
"""Qualify the pinned continuous shadow system on the existing local Mac; no Codex."""
from pathlib import Path,PurePosixPath
import hashlib,json,os,shutil,stat,sys,tempfile,zipfile
HERE=Path(__file__).resolve().parent
BASE='7b89561ebeec8b0fd1d224c8a0363128371f9de8'
V2_SHA='dec580770654ba6e1e069bcbac291a9337f44c6b52e0d713d84aa3133654a9e1'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def verify():
    m=json.loads((HERE/'package-manifest.json').read_text())
    if m['base_revision']!=BASE:raise ValueError('Frozen base differs')
    for name,want in m['files'].items():
        p=PurePosixPath(name);q=HERE.joinpath(*p.parts)
        if p.is_absolute() or '..' in p.parts or q.is_symlink() or not q.is_file() or not q.resolve().is_relative_to(HERE) or sha(q)!=want:raise ValueError('Package integrity mismatch: '+name)
    additions={p.relative_to(HERE).as_posix() for p in (HERE/'additions').rglob('*') if p.is_file() or p.is_symlink()}
    if additions!={p for p in m['files'] if p.startswith('additions/')}:raise ValueError('Unexpected browser addition membership')
    if sha(HERE/'uninterrupted-v2.zip')!=V2_SHA:raise ValueError('The qualified V2 package changed')
def unpack(dest):
    seen=set();total=0
    with zipfile.ZipFile(HERE/'uninterrupted-v2.zip') as archive:
        for info in archive.infolist():
            p=PurePosixPath(info.filename)
            if p.is_absolute() or '..' in p.parts or not p.parts or p.parts[0]!='lts-uninterrupted-recognition-v2' or stat.S_ISLNK(info.external_attr>>16):raise ValueError('Unsafe nested baseline archive')
            if info.is_dir():continue
            total+=info.file_size
            if info.filename in seen or len(seen)>=256 or total>30*1024*1024:raise ValueError('Nested archive bound exceeded')
            seen.add(info.filename);q=dest.joinpath(*p.parts);q.parent.mkdir(parents=True,exist_ok=True)
            with archive.open(info) as inp,q.open('xb') as out:shutil.copyfileobj(inp,out)
    return dest/'lts-uninterrupted-recognition-v2'
if __name__=='__main__':
    os.umask(0o077)
    try:
        verify()
        import run_candidate
        with tempfile.TemporaryDirectory(prefix='lts-cn-base-',dir='/tmp') as tmp:sys.exit(run_candidate.main(unpack(Path(tmp))))
    except (OSError,ValueError) as exc:
        print('BLOCKED:',exc,file=sys.stderr);sys.exit(2)
