"""Portable, standard-library verification of the file inventory, indices and exact controls."""
from pathlib import Path
import csv,hashlib,subprocess as sp,sys,json,collections,re
assert __debug__
top=Path(__file__).parent.resolve()
checks=top/'checks'
def rows(n):
    with (checks/(n+'.tsv')).open() as f:return list(csv.DictReader(f,delimiter='\t'))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
for line in (top/'SHA256SUMS').read_text().splitlines():
    h,n=line.split('  ',1)
    assert sha(top/n)==h,n
a=json.loads((checks/'audit.json').read_text())
s=json.loads((checks/'lean-summary.json').read_text())
raw=(checks/'lean-replay.txt').read_text().splitlines()
k={r['module']:r for r in rows('kernel')}
t={r['declaration']:r for r in rows('theorems')}
u=rows('anchors');core=rows('core')
assert set(t)=={r['declaration'] for r in u+core}
assert len(k)==a['used_modules']
assert len({r['declaration'] for r in u})==a['distinct']
assert len(core)==a['core_declarations']
assert {r['declaration'] for r in rows('profile_links')}<={r['declaration'] for r in u}
assert {r['profile'] for r in rows('profile_links')}==set(a['profiles'])
for r in u+core:
    d=t[r['declaration']];m=k[r['module']]
    assert r['sha256']==m['file_sha256'] and m['route']==d['route']
    assert d['module']==r['module']
    assert m['kernel']=='PASS' and 'replaying '+r['module'] in raw
    ax=d['axioms']
    assert set(ax.split(', '))<={'propext','Quot.sound','none'}
    expect='does not depend on any axioms' if ax=='none' else 'depends on axioms: ['+ax+']'
    assert raw[int(d['replay_file_line'])-1]=="'"+r['declaration']+"' "+expect
for m,rec in k.items():
    assert int(rec['checks'])==sum(x['module']==m for x in t.values())
assert collections.Counter(t[d]['route'] for d in {r['declaration'] for r in u})==s['cited_declarations']
for key,r in json.loads((checks/'typesetting.json').read_text()).items():
    filename='CNNA_Paper_GF_'+key+'_EN'
    for ext in ['pdf','tex']:assert sha(top/(filename+'.'+ext))==r[ext+'_sha256']
    tags={x['id'] for x in u if x['id'].startswith(key)}
    assert len(tags)==a['papers'][key]['groups']==r['lean_links']
    src=(top/(filename+'.tex')).read_text()
    assert all(src.count('textbf{'+tag+'}')==1 for tag in tags)
for script,name in [('controls','controls'),('recheck','replications')]:
    args=[sys.executable,'-I','-B',top/(script+'.py')]
    if script=='recheck':
        if len(sys.argv)==1:continue
        args.append(sys.argv[1])
    v=sp.check_output(args)
    assert json.loads(v)==json.loads((checks/(name+'.json')).read_text())
if len(sys.argv)>1:sp.run([sys.executable,'-I','-B',top/'host.py',sys.argv[1],'--plan'],check=True)
print('Integrity, indices and finite tests PASS. For the Lean run use host.py.')
