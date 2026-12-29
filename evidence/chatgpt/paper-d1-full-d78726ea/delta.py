"""Verify the revision against the exact first D1 draft read by both reviewers."""
import argparse
from collections import Counter
import csv
import hashlib
import io
from pathlib import Path
import subprocess as sp

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repo', type=Path, default=Path('.'))
args = parser.parse_args()
if not __debug__:
    raise SystemExit('Run without -O')
root = Path(__file__).resolve().parent
first = 'a81b14b3a61a56508068fc8f8fcaa74ec422d18e'
prefix = 'evidence/chatgpt/paper-d1-full-d78726ea/'

def old(name):
    return sp.check_output(['git', '-C', str(args.repo), 'show', first + ':' + prefix + name])

def new(name):
    return (root/name).read_bytes()

def anchors(read):
    return list(csv.DictReader(io.StringIO(read('anchors.tsv').decode()), delimiter='\t'))

def lines(read,name):
    return read(name).decode().splitlines()

for ext, expected in {
    'pdf': 'a18ecbb9ba18870d2a05c49af920abdcf0144c53ea0ffda9df2d0f54e4c9225c',
    'tex': 'c8cdb015637ff0870cc06a0287e3c120fe0a2aff6331c85df247bb40e4801148',
}.items():
    name = 'CNNA_Paper_D1_EN.' + ext
    assert hashlib.sha256(old(name)).hexdigest() == expected
    assert new(name) != old(name)
print('Reviewed draft matches both digests in Claude’s report')
for name in ['catalogue.py', 'catalogue.log', 'catalogue.tsv', 'companion.patch', 'companions.tsv']:
    assert old(name) == new(name), name
print('Catalogue and proposed companion edits unchanged')
a,b = anchors(old), anchors(new)
assert len(a) == 211 and b[:len(a)] == a
added = b[len(a):]
assert len(added) == 38 and all(r['layer'] == 'native' for r in added)
assert len({(r['revision'], r['path']) for r in b}) == 98
print('All 211 previous anchor rows unchanged. Additional native rows by section',
      dict(sorted(Counter(r['section'] for r in added).items())))
for name, count, delta in [('kernel.log',73,14), ('axioms.log',177,38)]:
    x,y = lines(old,name), lines(new,name)
    assert len(set(x)) == len(x) == count
    assert len(set(y)) == len(y) == count+delta
    assert set(x) < set(y)
    if name == 'axioms.log':
        assert {k.split("'")[1] for k in set(y)-set(x)} == {r['declaration'] for r in added}
    else:
        assert {k.removeprefix('replaying ') for k in set(y)-set(x)} <= {r['module'] for r in added}
    print(name, 'preserved', count, 'added', delta)
print('Run replay.py for source checks and document.py for links and typesetting')
