"""Check D1 PDF, links, source ranges, Lean anchors and dependency identities."""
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
parser.add_argument('--repo', type=Path, help='also check source locations on a Git repository containing all pinned objects')
args = parser.parse_args()
if not __debug__:
    raise SystemExit('Run without -O')
pdf = fitz.open(root/'CNNA_Paper_D1_EN.pdf')
tex = (root/'CNNA_Paper_D1_EN.tex').read_text(encoding='utf8')
assert len(pdf)==27
starts=[(item[1].split()[0], item[2]) for item in pdf.get_toc() if item[0]==1]
assert [s[0] for s in starts]==[str(n) for n in range(1,11)]+['A','B']
pages={key:(page,starts[i+1][1]) for i,(key,page) in enumerate(starts[:-1])}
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
num = len(re.findall(r'\\begin\{(?:theorem|prop|cor)\}',tex))
assert num==24
print('Numbered results',num)
assert "Corollary 7.4" in pdf[15].get_text()
assert '7.2' in pdf[16].get_text()
assert re.search(r'\\pinContrast\\#L1631-L1645',tex)
for f in ('real_hs_iff','real_hs_optimal','one_step','preserves','balanced_exists'):
    assert any(r['declaration']=='LocalStar.Rootless.AdaptiveHS.'+f for rows in keys.values() for r in rows)
assert sum(map(len,keys.values()))==347
assert sum(r['layer']=='D1-HS' for rows in keys.values() for r in rows)==95
if args.repo:
    git=['git','-C',str(args.repo)]
    proc=sp.Popen(git+['cat-file','--batch'],stdin=sp.PIPE,stdout=sp.PIPE)
    cache={}
    def get(rev, path):
        k=rev+':'+path
        if k not in cache:
            proc.stdin.write((k+'\n').encode())
            proc.stdin.flush()
            h=proc.stdout.readline().split()
            if len(h)!=3 or h[1]!=b'blob':
                raise SystemExit('Missing pinned git object '+k)
            data=proc.stdout.read(int(h[-1]))
            assert proc.stdout.read(1)==b'\n'
            cache[k]=data
        return cache[k]
    seen=set()
    for rows in keys.values():
        for r in rows:
            data=get(r['revision'],r['path'])
            assert hashlib.sha256(data).hexdigest()==r['sha256'],r
            lines=data.decode().splitlines()
            start,end=int(r['line']),int(r['last'])
            assert 1<=start<=end<=len(lines),r
            assert re.search(r'\b'+re.escape(r['declaration'].split('.')[-1])+r'\b', lines[start-1]), r
            key=(r['revision'],r['module'],r['declaration'])
            assert key not in seen,r
            seen.add(key)
            assert r['url'].endswith('/'+r['path']+'#L'+str(start)+'-L'+str(end)),r
    print('Pinned declarations, locations, file hashes',len(seen),'in',len(cache),'blobs')
    supplement='e4b806a03df50f9d20ecb75dbc193897f5f66d22'
    sub='candidates/staging/chatgpt/contrast-haar-20261229/'
    rows=list(csv.DictReader(get(supplement,sub+'checks/native.tsv').decode().splitlines(),delimiter='\t'))
    assert len(rows)==len(set(r['declaration'] for r in rows))==95
    for r in rows:
        data=get(supplement,sub+r['file'])
        assert hashlib.sha256(data).hexdigest()==r['sha256']
        assert r['declaration'].split('.')[-1] in data.decode().splitlines()[int(r['line'])-1],r
    print('Separate joint A and D1 native index',len(rows),'declarations')
    prefix='https://github.com/antaris82/CNNA-Research/blob/'
    blobs=cuts=0
    for uri in sorted(uris):
        if not uri.startswith(prefix): continue
        rev,link=uri[len(prefix):].split('/',1)
        path,_,frag=link.partition('#')
        lines=get(rev,path).decode().splitlines()
        blobs+=1
        if frag:
            m=re.fullmatch(r'L(\d+)(?:-L(\d+))?',frag)
            assert m and 1<=int(m[1])<=int(m[2] or m[1])<=len(lines),uri
            cuts+=1
    print('CNNA file links checked',blobs,'including',cuts,'ranges')
    hs='de86908bf8c9a6125a4049d9371f3a1625be7dad'
    stock=list(csv.DictReader(get(hs,'candidates/staging/chatgpt/d1-hs-20261229/checks/stock.tsv').decode().splitlines(),delimiter='\t'))
    assert len(stock)==593
    for r in stock:
        data=get(hs,r['path'])
        assert hashlib.sha256(data).hexdigest()==r['source_sha256'],r
        assert data==get('0fb50768c95fcfe1fa6959bec778936311b8bd69',r['path'])==get('d78726ea42cc091791aaee126b2063b10414bc37',r['path']),r
    print('Source-identical production dependencies at manuscript, baseline and proof commits',len(stock))
    proc.stdin.close()
    assert proc.wait()==0
