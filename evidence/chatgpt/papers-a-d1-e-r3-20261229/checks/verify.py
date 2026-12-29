from pathlib import Path
from collections import Counter
import csv
import hashlib
import json
import re
import sys

if not __debug__:
    raise SystemExit('Run this check without -O')
root = Path(__file__).resolve().parents[1]
src = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else root
repo = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else None

def rows(path):
    with path.open(encoding='utf-8') as f:
        return list(csv.DictReader(f, delimiter='\t'))

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

new = rows(src/'checks/native.tsv')
assert len(new) == len({r['declaration'] for r in new}) == 95
assert Counter(r['kind'] for r in new) == dict(theorem=79, structure=1, **{'def': 15})
assert {r['file'] for r in new} == {str(p.relative_to(src)) for p in (src/'lean').glob('*.lean')}
ax = (src/'checks/axioms.log').read_text()
kernel = (src/'checks/kernel.log').read_text()
for r in new:
    p = src/r['file']
    assert sha(p) == r['sha256'], p
    line = p.read_text().splitlines()[int(r['line'])-1]
    assert line.split()[:2] == [r['kind'],r['declaration'].split('.')[-1]], line
    a = re.search("'"+re.escape(r['declaration'])+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", ax)
    assert a and all(x.strip() in {'','propext','Quot.sound'} for x in (a[1] or '').split(',')), r
modules = [p for d in ('lean','deps') for p in (src/d).glob('*.lean')]
assert len(modules)==19 and len({p.stem for p in modules})==19
assert set(re.findall(r'^replaying (\S+)$',kernel,re.M))=={p.stem for p in modules}
print('19 recorded kernel replays, 95 source and axiom records, 79 theorems')
for d in ('A','D1','E'):
    p, = (root/d).glob('*.pdf')
    assert sha(p) in (root/'checks/document.log').read_text()
assert sha(root/'E/Manuscript.md') in (root/'checks/E/gfm.log').read_text()
assert 'All finite controls passed' in (root/'checks/D1/regression.log').read_text()
assert len(rows(root/'D1/anchors.tsv'))==249
pins = json.loads((root/'pins.json').read_text())
for k in ('H','M','A1','DF2','AF2','E2','BC','FGH','DTWO','TAIL'):
    assert re.fullmatch('[a-f0-9]{40}',pins[k])
print('Three PDFs, E Markdown, D1 register, revision keys')
if repo:
    mods = rows(root/'checks/E/modules.tsv')
    attempts = rows(root/'checks/E/attempts.tsv')
    endpoints = rows(root/'checks/E/endpoints.tsv')
    assert (len(mods),len(attempts),len(endpoints))==(231,16,2427)
    lines = {}
    for r in mods:
        p = repo/r['path']
        assert sha(p)==r['sha256'],p
        lines[r['path']]=p.read_text().splitlines()
    for r in attempts:
        assert sha(repo/r['manifest'])==r['sha256'],r['manifest']
    for r in endpoints:
        i,j=int(r['first']),int(r['last'])
        data=lines[r['path']]
        assert 1<=i<=j<=len(data),r
    print('231 module hashes, 16 manifest hashes, 2427 source range bounds against supplied checkout')
print('PASS. Index and archived logs only. Use replay.py for a new kernel run.')
