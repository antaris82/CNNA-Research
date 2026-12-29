"""Verify the pinned sources and replay just the D1 import closure with Lean 4.35.0."""
import argparse
import csv
import hashlib
import os
import re
import subprocess as sp
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = 'd78726ea42cc091791aaee126b2063b10414bc37'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repo', default='.', type=Path)
group = parser.add_mutually_exclusive_group()
group.add_argument('--lean', action='store_true', help='compile in a clean temporary directory, replay and query')
group.add_argument('--replay-from', type=Path, help='reuse an explicitly trusted olean directory, then replay and query')
args = parser.parse_args()
if not __debug__:
    raise SystemExit('Run without -O')
repo = args.repo.resolve()
git = ['git', '-C', str(repo)]
anchors = list(csv.DictReader((HERE / 'anchors.tsv').open(encoding='utf8'), delimiter='\t'))
paths = sp.check_output(git + ['ls-tree', '-r', '--name-only', BASE], text=True).splitlines()
by_name = defaultdict(list)
for path in paths:
    if path.endswith('.lean') and not path.startswith(('candidates/', 'knowledge/', 'CONTINUUM_RESEARCH/')):
        parts = path[:-5].split('/')
        for start in range(len(parts)):
            by_name['.'.join(parts[start:])].append(path)
cat = sp.Popen(git + ['cat-file', '--batch'], stdin=sp.PIPE, stdout=sp.PIPE)
cache = {}
def fetch(rev, path):
    key = rev + ':' + path
    if key not in cache:
        cat.stdin.write((key + '\n').encode())
        cat.stdin.flush()
        h = cat.stdout.readline().split()
        if len(h) != 3 or h[1] != b'blob':
            raise SystemExit('Missing Git object. Fetch the pinned revision for ' + key)
        cache[key] = cat.stdout.read(int(h[-1]))
        assert cat.stdout.read(1) == b'\n'
    return cache[key]

supp = {}
seen = set()
groups = [[], []]
for r in anchors:
    data = fetch(r['revision'], r['path'])
    assert hashlib.sha256(data).hexdigest() == r['sha256'], r
    lines = data.decode().splitlines()
    a, b = int(r['line']), int(r['last'])
    assert 1 <= a <= b <= len(lines), (r['path'], a, b, len(lines))
    assert re.search(r'\b' + re.escape(r['declaration'].split('.')[-1]) + r'\b', lines[a - 1]), r
    assert (r['revision'], r['module'], r['declaration']) not in seen, r
    seen.add((r['revision'], r['module'], r['declaration']))
    if r['layer'] == 'comparison':
        continue
    side = r['revision'] != BASE
    groups[side].append(r)
    if side:
        supp[r['module']] = data
    else:
        assert by_name[r['module']] == [r['path']], r
print('Anchors', len(seen), dict(Counter(r['layer'] for r in anchors)))
order = {}
def visit(m):
    if m in order or m.split('.')[0] in ('Init', 'Lean', 'Std'):
        return
    if m in supp:
        data = supp[m]
    else:
        assert len(by_name[m]) == 1, (m, by_name[m])
        data = fetch(BASE, by_name[m][0])
    for dep in re.findall(rb'(?m)^\s*(?:public\s+)?import\s+([\w.]+)', data):
        visit(dep.decode())
    order[m] = data
for group in groups:
    for m in sorted(set(r['module'] for r in group)):
        visit(m)
cat.stdin.close()
assert cat.wait() == 0
print('Native import closure excluding Lean standard modules', len(order) - len(supp))
print('Additional study modules', len(supp))
flags = rb'(?m)^\s*(?:public\s+)?(?:import\s+Mathlib\b|axiom\s+)|\b(?:sorry|admit|native_decide)\b'
def uncomment(data):
    while True:
        t = re.sub(rb'/-((?!/-|-/).)*-/', b' ', data, flags=re.S)
        if t == data:
            return re.sub(rb'--[^\n]*', b'', t)
        data = t
hits = [m for m, data in order.items() if re.search(flags, uncomment(data))]
assert not hits, hits
print('Lexical scan of closure passed (see pattern in replay.py)')

def axioms(log):
    result = {}
    for line in log.splitlines():
        p = re.fullmatch(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        assert p and p[1] not in result, line
        ax = sorted(p[2].split(', ')) if p[2] else []
        assert set(ax) <= {'propext', 'Quot.sound'}, line
        result[p[1]] = ax
    return result
expected = axioms((HERE / 'axioms.log').read_text())
assert set(expected) == {r['declaration'] for group in groups for r in group}
klog = (HERE / 'kernel.log').read_text().splitlines()
modules = [sorted(set(r['module'] for r in group)) for group in groups]
assert sorted(klog) == sorted('replaying ' + m for group in modules for m in group)
print('Saved evidence matches', len(klog), 'module names and', len(expected), 'declarations')
if not (args.lean or args.replay_from):
    print('Source verification only. Use --lean to compile and replay.')
    raise SystemExit()
version = sp.check_output(['lean', '--version'], text=True).strip()
assert 'version 4.35.0,' in version, version
print(version, flush=True)
prefix = Path(sp.check_output(['lean', '--print-prefix'], text=True).strip())
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    lib = args.replay_from.resolve() if args.replay_from else root / 'oleans'
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [lib, prefix / 'lib/lean'])), LEAN_NUM_THREADS='1')
    def run(*cmd, query=None):
        for attempt in range(3):
            try:
                return sp.check_output([str(prefix / 'bin' / cmd[0]), *cmd[1:]], cwd=root, env=env,
                                       input=query, text=True, stderr=sp.STDOUT)
            except sp.CalledProcessError as e:
                if e.returncode != -9 or attempt == 2 or (cmd[0] != 'leanchecker' and query is None):
                    raise
                print('SIGKILL, retrying', *cmd, 'after delay', flush=True)
                time.sleep(6 * (attempt + 1))
    try:
        if args.lean:
            for i, (m, data) in enumerate(order.items(), 1):
                name = m.replace('.', '/')
                src = Path(name + '.lean')
                (root / src).parent.mkdir(parents=True, exist_ok=True)
                (root / src).write_bytes(data)
                out = lib / (name + '.olean')
                out.parent.mkdir(parents=True, exist_ok=True)
                if i % 50 == 0:
                    print('Build', i, 'of', len(order), flush=True)
                run('lean', '-DwarningAsError=true', '-o', str(out), str(src))
        cache.clear()
        order.clear()
        by_name.clear()
        fresh = ''
        for mods, group in zip(modules, groups):
            for m in mods:
                log = run('leanchecker', '--verbose', m)
                assert ('replaying ' + m) in log.splitlines(), log
                print(log.strip(), flush=True)
            query = ''.join('import ' + m + '\n' for m in mods) + '\n'
            query += ''.join('#print axioms ' + r['declaration'] + '\n' for r in group)
            fresh += run('lean', '-DwarningAsError=true', '--stdin', query=query)
        assert axioms(fresh) == expected
        print('Lean replay and all axiom sets match')
    except sp.CalledProcessError as e:
        print(e.output)
        raise
