"""Verify the frozen review manifest, two source deltas and their rendered pages."""
import csv
import hashlib
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

import fitz

if not __debug__:
    raise RuntimeError("Run this check without -O")

here = Path(__file__).resolve().parent
repo = here.parents[2]
papers = repo / 'papers'


def rows(path):
    with path.open(encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f, delimiter='\t'))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def links(source):
    return [x.replace(r'\#', '#').replace(r'\_', '_')
            for x in re.findall(r'https://[^{} ]+\.lean[^{} ]*', source)]


def pdf_info(path, render):
    text, images, urls, local = [], [], Counter(), Counter()
    with fitz.open(path) as doc:
        assert not doc.is_repaired and not doc.needs_pass and len(doc)
        for i, page in enumerate(doc, 1):
            t = ' '.join(page.get_text().split())
            assert t and '\ufffd' not in t, (path, i)
            text.append(t)
            for x in page.get_links():
                if x.get('uri'):
                    urls[i, x['uri']] += 1
                else:
                    local[i, x.get('page'), x.get('nameddest')] += 1
            if render:
                images.append(sha(page.get_pixmap(dpi=96).samples))
    return text, images, urls, local


def check_pair(row, stem, current):
    name, previous = row['next'], row['previous']
    a2 = name == 'A.2R8'
    old_dir = here.parent / 'a2r7-review-3c693eca' if a2 else papers / 'D.2'
    old = old_dir / ('CNNA_' + previous.replace('.', '') + '_EN')
    for ext in ['tex', 'pdf']:
        assert sha(old.with_suffix('.' + ext).read_bytes()) == row[ext + '_sha256']
    before, after = old.with_suffix('.tex').read_bytes(), stem.with_suffix('.tex').read_bytes()
    changes = [r for r in rows(here / 'CHANGES.tsv') if r['paper'] == name]
    lines = before.splitlines(keepends=True)
    for change in changes:
        i = int(change['line']) - 1
        x, y = change['before'].encode(), change['after'].encode()
        assert lines[i].count(x) == 1
        lines[i] = lines[i].replace(x, y)
    assert b''.join(lines) == after and links(before.decode()) == links(after.decode())
    assert len(changes) == (2 if a2 else 11)
    patch = here / (previous.replace('.', '') + '_TO_' + name.replace('.', '') + '.patch')
    with tempfile.TemporaryDirectory() as d:
        src = Path(d) / 'source.tex'
        src.write_bytes(before)
        subprocess.run(['patch', '--silent', '--batch', '--forward', '--fuzz=0', src],
                       input=patch.read_bytes(), check=True)
        assert src.read_bytes() == after
    prior = pdf_info(old.with_suffix('.pdf'), True)
    assert len(prior[0]) == len(current[0]) and prior[2:] == current[2:]
    wanted = [1] if a2 else [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13]
    for k in (0, 1):
        changed = [i for i, (x, y) in enumerate(zip(prior[k], current[k]), 1) if x != y]
        assert changed == wanted, (name, k, changed)
    for i, (x, y) in enumerate(zip(prior[0], current[0]), 1):
        x = x.replace(previous, name)
        if a2:
            x = x.replace('Then someone asked why we had chosen that rule.',
                          'Then someone asked about that rule.')
        else:
            x = x.replace('(N, ', '(Native, ').replace('(C, ', '(Mathlib, ')
            if i == 2:
                x = x.replace(' ', '')
                y = y.replace('in- puts', 'inputs').replace(' ', '')
        assert x == y, (name, i)
    if a2:
        assert current[0][0].count('Then someone asked about that rule.') == 1
    else:
        hdr = [(i, s) for i, t in enumerate(current[0], 1)
               for s in re.findall(r'(?:Proposition|Theorem) [0-9.]+ \((Native|Mathlib), ', t)]
        assert hdr == [(i, 'Mathlib' if i in (3, 5) else 'Native') for i in wanted[1:]]
    print(name, 'exact patch, same PDF link targets by page',
          sum(current[2].values()), 'external,', sum(current[3].values()), 'internal',
          'changed pages', wanted)


def check_heads():
    index = here.parent / 'series-s1-terminology-3c693eca' / 'ANCHORS.tsv'
    assert sha(index.read_bytes()) == '96ac361f607e329e10e7b9e4fdc1efca9d65ea91e945fbb3a97fd9ed6ef95af3'
    source = (papers / 'D.2/CNNA_D2R9_EN.tex').read_text(encoding='utf-8').splitlines()
    anchors = [x for x in rows(index) if x['paper'] == 'D.2']
    files, totals = {}, Counter()
    for n, line in zip([133,157,178,222,268,280,333,403,432,511],
                       [139,163,188,233,275,295,344,414,442,517]):
        label = 'Mathlib' if n in [157,222] else 'Native'
        assert re.search(r'\\begin\{(?:theorem|prop)\}\[' + label + ', ', source[n-1])
        assert line == next(i for i in range(n+1, len(source)+1) if source[i-1].startswith(r'\sources{'))
        selected = [x for x in anchors if int(x['new_line']) == line]
        assert selected and links(source[line-1]) == [x['target'] for x in selected]
        for x in selected:
            url, pos = x['target'].split('#')
            ref, path = url.split('/blob/')[1].split('/', 1)
            assert ('/MATHLIB_BRIDGE/' in url) == (label == 'Mathlib')
            if url not in files:
                data = ((Path(sys.argv[1]) / Path(path).name).read_bytes() if len(sys.argv) > 1
                        else subprocess.check_output(['git', 'show', ref + ':' + path], cwd=repo))
                files[url] = data.decode().splitlines()
            bounds = [int(x) for x in re.findall(r'\d+', pos)]
            part = '\n'.join(files[url][bounds[0]-1:bounds[-1]])
            assert sha(part.encode()) == x['range_sha256']
            assert not re.search(r'\b(sorry|admit|native_decide)\b', part)
            totals[label] += 1
    assert totals == {'Native':39, 'Mathlib':7} and len(files) == 26
    print('D.2R9: 10 headings, 26 Lean files, range hashes', dict(totals))


bases = {r['next']: r for r in rows(here / 'BASES.tsv')}
manifest = rows(here / 'MANIFEST.tsv')
assert len(manifest) == len({r['paper'].split('R')[0] for r in manifest}) == 14
assert set(bases) == {'A.2R8', 'D.2R9'}
for rec in manifest:
    name = rec['paper']
    stem = papers / name.split('R')[0] / ('CNNA_' + name.replace('.', '') + '_EN')
    for ext in ['tex', 'pdf']:
        path = stem.with_suffix('.' + ext)
        assert path.name == rec[ext] and sha(path.read_bytes()) == rec[ext + '_sha256']
        blob = subprocess.check_output(['git', 'hash-object', path], text=True).strip()
        assert blob == rec[ext + '_blob']
    text = stem.with_suffix('.tex').read_text(encoding='utf-8')
    pdf = pdf_info(stem.with_suffix('.pdf'), name in bases)
    assert name in pdf[0][0] and len(pdf[0]) == int(rec['pages'])
    assert not re.search(r'\\begin\{[^}]+\}\[[NC], ', text)
    assert not re.search(r'(?:Theorem|Proposition) [0-9.]+ \([NC], ', ' '.join(pdf[0]))
    src = Counter(links(text))
    uris = Counter()
    for (_, uri), count in pdf[2].items():
        if '.lean' in uri:
            uris[uri] += count
    assert set(src) == set(uris) and not src - uris and sum(src.values()) == int(rec['lean_links'])
    if name in bases:
        check_pair(bases[name], stem, pdf)
check_heads()
print('PASS: 14 PDF/TeX pairs,', sum(int(r['pages']) for r in manifest), 'pages,',
      sum(int(r['lean_links']) for r in manifest), 'Lean references in TeX with PDF targets')
