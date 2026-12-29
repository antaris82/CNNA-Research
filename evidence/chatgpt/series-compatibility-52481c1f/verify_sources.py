"""Verify the cited Lean files and the two D.1 inventories using a local Git object database. No Lean execution."""
import argparse, csv, io, re, subprocess, hashlib, collections
from pathlib import Path
from functools import lru_cache
a=argparse.ArgumentParser(description=__doc__)
a.add_argument("git_dir", type=Path)
a.add_argument("papers", type=Path)
a.add_argument("output", type=Path)
args=a.parse_args()
if not __debug__:raise SystemExit("Run without Python optimization so that checks stay active.")
out=args.output
out.mkdir(exist_ok=True,parents=True)
snapshot='1f91a2127cb34fcc04724cb8ab4554310972d50e'
tree='302b5257d275d47a4ea4ddda203c3683c40347a0'
def git(*a):
    return subprocess.check_output(['git','-C',str(args.git_dir),*a])
@lru_cache(None)
def read(commit,path):
    return git('show',commit+':'+path)
def write(name,rows):
    with (out/(name+'.tsv')).open('w') as f:
        csv.writer(f,delimiter='\t',lineterminator='\n').writerows(rows)
names=[]
inventory=[['inventory','revision','path','sha256','line','declaration','axioms']]
for label,rev,folder,expected in [
    ('Joint','e4b806a03df50f9d20ecb75dbc193897f5f66d22','contrast-haar-20261229',(14,4,53,38)),
    ('Diagonal','de86908bf8c9a6125a4049d9371f3a1625be7dad','d1-hs-20261229',(7,8,67,20))]:
    d='candidates/staging/chatgpt/'+folder+'/'
    def check(f):return read(rev,d+'checks/'+f).decode()
    rows=list(csv.DictReader(io.StringIO(check('native.tsv')),delimiter='\t'))
    axs={}
    for line in check('axioms.log').splitlines():
        m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
        assert m and m[1] not in axs,line
        axs[m[1]]=tuple(sorted((m[2] or '').split(', '))) if m[2] else ()
    modules=set()
    assert len(rows)==len(axs)==95 and {x['declaration'] for x in rows}==set(axs)
    for x in rows:
        path=x['file'] if 'file' in x else 'lean/'+x['module']+'.lean'
        file=read(rev,d+path)
        assert hashlib.sha256(file).hexdigest()==x['sha256']
        name=x['declaration']
        line=file.decode().splitlines()[int(x['line'])-1]
        assert name.split('.')[-1] in line,(line,name)
        modules.add(Path(path).stem)
        inventory.append([label,rev,d+path,x['sha256'],x['line'],name,', '.join(axs[name]) or 'none'])
    assert modules<=set(re.findall('(?m)^replaying (\\S+)',check('kernel.log')))
    counts=collections.Counter(axs.values())
    result=len(modules),counts[()],counts[('Quot.sound',)],counts[('Quot.sound','propext')]
    print(label,result,len(rows))
    assert result==expected
    names.append(set(axs))
assert not names[0]&names[1]
write('D1_INVENTORIES',inventory)
mat=collections.defaultdict(list)
anchors=re.compile(r'https://github\.com/antaris82/CNNA-Research/blob/([0-9a-f]{40})/([^{}\s]+?\.lean)(?:\\?#L(\d+)(?:-L(\d+))?)?')
def lookup(commit):
    return {f:meta.split()[2] for en in git('ls-tree','-rz','--full-tree',commit).decode().split('\0') if en for meta,f in [en.split('\t',1)] if f.endswith('.lean')}
snap=lookup(tree)
assert len(snap)==6219
for n in sorted(args.papers.iterdir()):
    if not n.is_dir() or not re.fullmatch('[A-Z][.][1-4]',n.name):continue
    tex=max(n.glob('CNNA_*R*_EN.tex'),key=lambda f:int(re.search(r'R(\d+)_EN',f.name)[1]))
    for c,p,b,e in anchors.findall(tex.read_text()): mat[n.name].append((c,p,int(b or '1'),int(e or b or '1')))
assert len(mat)==15
targets=set(x for n in mat if n!='Y.1' for x in mat[n])
assert len(targets)==2557 and sum(len(v) for n,v in mat.items() if n!='Y.1')==2863
table={}
for c in sorted({c for v in mat.values() for c,*_ in v}):
    obj=tree if c==snapshot else c
    pins=lookup(obj)
    for p in set(p for v in mat.values() for rev,p,*_ in v if rev==c):
        table[c,p]=pins[p],snap.get(p,'')
blobs=sorted(set(x[0] for x in table.values()))
raw=subprocess.check_output(['git','-C',str(args.git_dir),'cat-file','--batch'],input=('\n'.join(blobs)+'\n').encode())
stream=io.BytesIO(raw)
lines={}
for sha in blobs:
    h,typ,size=stream.readline().decode().strip().split()
    data=stream.read(int(size))
    assert h==sha and typ=='blob' and stream.read(1)==b'\n'
    lines[h]=len(data.splitlines())
summary=[['paper','revision','links','same_blob','different_blob','path_absent']]
details=[['paper','revision','path','pinned_blob','snapshot_blob','links']]
for n,v in mat.items():
    for c,k in collections.Counter(a[0] for a in v).most_common():
        same=diff=outside=0
        for p,freq in sorted(collections.Counter(p for rev,p,*_ in v if rev==c).items()):
            h,g=table[c,p]
            if h==g:same+=1
            elif not g:outside+=1
            else:diff+=1
            details.append([n,c,p,h,g,freq])
        summary.append([n,c,k,same,diff,outside])
    for c,p,b,e in v:assert 1<=b<=e<=lines[table[c,p][0]],(n,p,b,e,lines[table[c,p][0]])
pairs={(c,p) for c,p,b,e in targets}
assert len(pairs)==1112 and len(set(p for _,p in pairs))==995 and sum(table[k][0]==table[k][1] for k in pairs)==964 and sum(not table[k][1] for k in pairs)==148
write('PINS',summary)
write('FILES',details)
print('Verified all file objects and line ranges. The 14 papers cite 964 matching pairs and 148 outside this snapshot. Y.1 counted separately.')
d2='197447d22d69ee99d2ce36a319e7081ce75b106b'
decl=list(csv.DictReader(io.StringIO(read(d2,'evidence/chatgpt/series-s1/D2/anchors.tsv').decode()),delimiter='\t'))
assert len(decl)==len(set(x['declaration'] for x in decl))==133
assert collections.Counter(x['classical_choice'] for x in decl)=={'true':74,'false':59}
d2files=set()
for v in decl:
    c,p,s,t=anchors.search(v['corrected_source']).groups()
    d2files.add(p)
    assert p not in snap and p.startswith('evidence/chatgpt/series-s1/D2/')
    text=read(c,p).decode().splitlines()
    assert v['declaration'].split('.')[-1] in '\n'.join(text[int(s)-1:int(t or s)])
assert len(d2files)==6
print('D.2 comparison index 74 of 133. Six files outside the snapshot.')
from fractions import Fraction as Q
# The mode eigenvalue for one admitted child and adjacent widths.
for q in range(2,257):
    l=Q(q-1,q**3)
    c=2*l-1
    a=1-8*l*(1-l)
    delta=16*l*(1-l)*(1-2*l)**2
    assert a==2*c*c-1 and a*a==1-delta and 0<a<1
    if q==2:assert l==Q(1,8) and a==Q(1,8) and a*a==Q(1,64) and l*(1-l)==Q(7,64)
for q in range(2,257):
    mass=Q(1,4)+sum(Q(j,j+1)**2-Q(j-1,j)**2 for j in range(2,q))
    assert mass==Q(q-1,q)**2
for a in range(-100,101):
    for d in range(1,101):
        t=1+abs(a)
        x,y,z=t+d+a,t+d,t
        assert min(x,y,z)>0 and y>z and Q(x-y,y-z)==Q(a,d)
        assert (len({x,y,z})==3)==(a not in (0,-d))
print('Rational samples passed for 255 widths, 255 weight prefixes and 20100 unary witnesses or exclusions.')
