"""Check PDF structure, source links, page placement and the optional companion patch."""
from pathlib import Path
from collections import defaultdict
import csv
import argparse
import hashlib
import re
import subprocess as sp
import tempfile
import fitz

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repo', type=Path, help='also reconstruct all three companion sources and test the patch')
args = parser.parse_args()
if not __debug__:
    raise SystemExit('Run without -O')
pdf = fitz.open(root/'CNNA_Paper_D1_EN.pdf')
tex = (root/'CNNA_Paper_D1_EN.tex').read_text(encoding='utf8')
assert len(pdf)==33
pages = {'1':(1,2), '2':(3,4), '3':(5,7), '4':(8,10), '5':(11,13), '6':(14,17),
         '7':(18,20), '8':(21,22), '9':(23,26), '10':(27,28), 'A':(29,31)}
uris=defaultdict(set)
internal=0
for i,p in enumerate(pdf,1):
    assert not re.search(r'\?\?|\ufffd',p.get_text()), i
    for link in p.get_links():
        if 'uri' in link:
            uris[link['uri']].add(i)
        elif 'page' in link:
            assert 0<=link['page']<len(pdf)
            internal+=1
    for x0,y0,x1,y1,*_ in p.get_text('words'):
        assert x0>0 and y0>0 and x1<p.rect.width and y1<p.rect.height, i
keys=defaultdict(list)
for row in csv.DictReader((root/'anchors.tsv').open(encoding='utf8'),delimiter='\t'):
    keys[row['key']].append(row)
for name,rows in keys.items():
    first = min(int(r['line']) for r in rows)
    last = max(int(r['last']) for r in rows)
    base = {r['url'].split('#')[0] for r in rows}
    assert len(base)==1
    u=base.pop()+'#L'+str(first)+'-L'+str(last)
    low,high=pages[rows[0]['section']]
    assert u in uris and any(low<=n<=high for n in uris[u]), (name,u,uris[u])
print('Pages',len(pdf),'distinct URIs',len(uris),'internal links',internal)
print('Verified source link groups in designated sections',len(keys),'anchors',sum(map(len,keys.values())))
labels=re.findall(r'\\label\{([^}]+)\}',tex)
refs=re.findall(r'\\(?:ref|eqref|pageref)\{([^}]+)\}',tex)
assert len(labels)==len(set(labels)) and set(refs)<=set(labels)
print('Numbered results',len(re.findall(r'\\begin\{(?:theorem|prop|cor)\}',tex)))
sources=list(csv.DictReader((root/'companions.tsv').open(encoding='utf8'),delimiter='\t'))
for row in sources:
    url='https://github.com/antaris82/CNNA-Research/blob/'+row['revision']+'/'+row['path']
    assert any(uri.split('#')[0]==url for uri in uris),url
print('Companion editions linked',len(sources))
if args.repo:
    with tempfile.TemporaryDirectory() as td:
        for row in sources:
            data=sp.check_output(['git','-C',str(args.repo),'show',row['revision']+':'+row['path']])
            assert hashlib.sha256(data).hexdigest()==row['sha256']
            p=Path(td)/row['path']
            p.parent.mkdir(parents=True,exist_ok=True)
            p.write_bytes(data)
        for opts in [['--check'],[]]:
            sp.run(['git','apply','--no-index',*opts,str(root/'companion.patch')],cwd=td,check=True)
        for row in sources:
            assert hashlib.sha256((Path(td)/row['path']).read_bytes()).hexdigest()==row['patched_sha256']
        print('Companion patch applies, before/after hashes match')
