from pathlib import Path
import csv,collections
r=Path('/tmp/dot-r2-review');p=Path('/tmp/dot-p0-integration/hgroup-stage');w=p.parent
mods=set((p/'order.txt').read_text().splitlines())
x={}
for id in ('CL-283','CL-284','CL-285','CL-286','CL-289'):
 d=next((r/'candidates'/id).glob('*/MANIFEST.json')).parent
 for l in (d/'axioms.log').read_text().splitlines():
  m,n,a=l.split('\t')
  if m not in mods:continue
  k=(m,n)
  if k in x:assert x[k]==a,k
  x[k]=a
y={}
for l in (p/'axioms.log').read_text().splitlines():
 m,n,a=l.split('\t');m=m.removeprefix('DotP0H.');n=n.replace('DotP0H.','').replace('DotP0H_','');assert m in mods
 k=(m,n);assert k not in y;k=(m,n);y[k]=a
print('Expected deduplicated candidate+support constants',len(x),'current',len(y));print('profile counts',collections.Counter(y.values()))
print('missing',len(x.keys()-y.keys()),'new',len(y.keys()-x.keys()))
for q in sorted(x.keys()-y.keys())[:15]:print('old',q)
for q in sorted(y.keys()-x.keys())[:15]:print('new',q)
aliases={('AdjacentBeat','CNNA.PaperFNativeSampling.fourQ.eq_1'):('3478483376','3409539947'),('AdjacentBeat','CNNA.PaperFNativeSampling.twoQ.eq_1'):('3347951531','1483525736')}
assert set(x)-set(y)==set(aliases) and not set(y)-set(x)
assert all(x[k]==v for k,v in y.items())
logs={}
for l in (p/'combined-equations-hash.log').read_text().splitlines():
 if l.startswith('DotP0H.TerminalScale\t'):
  m,n,ax,th,vh=l.split('\t');logs[n]=(m,ax,th,vh)
for k,(th,vh) in aliases.items():
 assert logs[k[1]]==('DotP0H.TerminalScale', x[k], th,vh)
print('PASS 2341 normal constants exact; 2 existing generated equation aliases exact live axiom/type/value hash vs canonical graph, not new constants.')
