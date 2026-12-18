from pathlib import Path
import sys, tomllib, re, hashlib, json
repo=Path(sys.argv[1]).resolve()
source=Path(sys.argv[2]).resolve()
baseline=sys.argv[3]
roots={repo/x.get('srcDir','.') for x in tomllib.loads((repo/'lakefile.toml').read_text())['lean_lib']}
mapping={}
for root in roots:
    for p in root.rglob('*.lean'):
        mapping.setdefault('.'.join(p.relative_to(root).with_suffix('').parts),set()).add(p)
queue=[m for p in source.glob('Native*Draft.lean') for m in re.findall(r'^import (.+)$',p.read_text(),re.M)]
checked={}; external=set()
while queue:
    m=queue.pop()
    if m in checked or m in external: continue
    paths=mapping.get(m,set())
    if not paths:
        external.add(m)
        continue
    assert len(paths)==1,(m,paths)
    p=next(iter(paths)); b=p.read_bytes()
    checked[m]={'path':str(p.relative_to(repo)),'sha256':hashlib.sha256(b).hexdigest()}
    queue.extend(re.findall(r'^import (.+)$',b.decode(),re.M))
assert not external,external
print(json.dumps({'baseline':baseline,'modules':dict(sorted(checked.items())),'external_explicit_imports':sorted(external)},indent=2))
