from pathlib import Path
import json,subprocess
repo='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/'
heads={'old':'ae1c4d472fc5d7524b708d6dbc6fc6a6b97afdb1','bounded':'dd054bc86d76b81936678a768620d5445a5e4702','policy':'3a74926192bfc276d564411f1bd244d413e492e2'}
for name,blob in json.loads(Path('blobs.json').read_text()).items():
    path=Path(name)
    path.parent.mkdir(exist_ok=True)
    assert subprocess.check_output(['git','hash-object',name],text=True).strip()==blob, name
    print(name,blob)
a,b,c=[Path(f).read_bytes() for f in ('old','bounded','tools/lint.py')]
def raise_cap(t):
    return t.replace(b'cap_kib = 512',b'cap_kib = 1024 if ftype in ("proof", "step") else 512').replace(b'Proofs are capped at 512 KiB',b'Proofs and steps default to 1 MiB')
assert raise_cap(a)==c
Path('integrated').write_bytes(raise_cap(b))
assert subprocess.check_output(['git','hash-object','integrated'],text=True).strip()=='4b82eb98f7f3caceea8975ef7b93691f8a870877'
