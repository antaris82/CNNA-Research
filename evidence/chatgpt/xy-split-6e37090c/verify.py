"""Read the actual pinned Git objects and check the two manuscripts. No Git writes."""
from pathlib import Path
import subprocess as sp, csv, io, json, os, re, sys, tempfile, hashlib
import fitz

root=Path(__file__).resolve().parents[3]
papers=root/'papers'
code=Path(sys.argv[1]).resolve()
parent='6e37090cf3bb15df38602b7bb014c483576c91b8'
pilot='bbeeba2b3ba08aa85af945356c761bd6c27bf7da'
paper='0c1fe65fb3afc9f486e49d81ba0518066d697922'
later='8b8feea6ef0542fe9a27aa6d439d9690ffe8348d'
control='17da75d5bac2d36a994e74e15ed63b29cdd24469'
previous='af3f417520fc917c10cacae2a82aced3ee67f3ae'
def verify(t,what):
    if not t: raise ValueError(what)
def obj(h,f):
    return sp.check_output(['git','-C',str(code),'show',h+':'+f])
def run(p,*args):
    return sp.check_output([sys.executable,'-B',str(p),*map(str,args)])
def register(h):
    rows=list(csv.DictReader(io.StringIO(obj(h,'papers/SERIES.tsv').decode()),delimiter='\t'))
    choose=[r for r in rows if r['status']=='review']
    sel={(r['number'],r['revision']):r for r in choose}
    verify(len(choose)==len(sel)==14,'selection')
    return sel
s0,s1=register(paper),register(later)
verify(set(s0)==set(s1),'revision set')
votes=[]
for k in s0:
    for col,val in s0[k].items():
        if val!=s1[k][col]:
            verify(col in ('claude_vote','dot_vote') and val=='PENDING' and s1[k][col].startswith('PASS'),[k,col])
            votes.append((k,col))
    for h in (paper,later):
        for field in ('source','pdf'):
            verify(hashlib.sha256(obj(h,'papers/'+s0[k][field])).hexdigest()==s0[k][field+'_sha256'],[k,field])
verify(len(votes)==20 and len(set(k for k,c in votes))==10,'ten pairs')
print('PASS register. 14 review rows, 20 changed vote fields in 10 rows, 56 source/PDF hashes, all other active fields equal')
y4=obj(parent,'papers/Y.1/CNNA_Y1R4_EN.tex').decode().splitlines()
x=(papers/'X.1/CNNA_X1R1_EN.tex').read_text()
y=(papers/'Y.1/CNNA_Y1R5_EN.tex').read_text()
expected='\n'.join(y4[235:482]).replace('We now turn from posing questions to studying how one project checked its answers. ','')
verify(x.count(expected)==1 and x.endswith('\n'.join(y4[482:])+'\n'),'study text, appendix and references')
verify(x.count(r'\bibitem')==8 and r'\bibitem' not in y,'bibliography')
for l in y4[235:482]:
    if l.startswith((r'\section{',r'\newpagepart{')):
        verify(l not in y,'residual study section')
verify('Section~12' not in y and 'methodpart' not in x+y,'stale cross-reference')
print('PASS study text. 10 sections with one lead-in removed, appendix and 8 references identical')
st=papers/'X.1/Study'
for f in [*(st/'inputs').iterdir(),*st.glob('*.json'),st/'check_catalogue.py']:
    verify(f.read_bytes()==obj(parent,'papers/Y.1/Study/'+str(f.relative_to(st))),f.name)
for tag,n in [('Y1R5',5),('X1R1',13)]:
    pdf=fitz.open(papers/(tag[0]+'.1')/('CNNA_'+tag+'_EN.pdf'))
    verify(len(pdf)==n,tag)
    links=[a for p in pdf for a in p.get_links()]
    for a in links:
        if 'uri' in a:
            verify(a['uri'].startswith('https://'),a)
        else:
            verify(0<=a.get('page',-1)<n,a)
    dest=1 if tag=='Y1R5' else 0
    for p in pdf:
        verify(any(a.get('page')==dest for a in p.get_links()),'contents return')
        verify('??' not in p.get_text(),'unresolved reference')
    print('PASS',tag,n,'pages,',len(links),'link annotations,',sum('uri' not in a for a in links),'internal targets and all contents returns')
with tempfile.TemporaryDirectory() as d:
    base=Path(d)/'papers'
    for name in ['A.2/CNNA_A2R16_EN.tex','Z.1/CNNA_Z1R7_EN.tex']:
        p=base/name
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(obj(parent,'papers/'+name))
    sp.run(['git','apply','--check',str(Path(__file__).resolve().with_name('links.patch'))],cwd=d,check=True)
    for row in csv.DictReader((st/'inputs/sources.tsv').open(),delimiter='\t'):
        p=base/row['path']
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(obj(parent,'papers/'+row['path']))
    files=[]
    for h in [control,previous]:
        p=Path(d)/h
        p.write_bytes(obj(h,'state.json'))
        files.append(p)
    verify(run(st/'reproduce.py','--papers',base,'--check-originals',*files,code/'knowledge/config_migrations')==(st/'results.json').read_bytes(),'counts')
print('PASS cross-reference patch dry run, 14 pinned manuscript sources, two control files and four migrations, exact historical results')
for script,f in [('check_catalogue.py','catalogue.json'),('check_examples.py','examples.json')]:
    verify(run(st/script,code)==(st/f).read_bytes(),script)
    print('PASS byte-exact',f)
daily=papers/'X.1/Daily'
raw=run(daily/'observe.py',code,pilot,'2026-12-30')
verify(raw==(daily/'pilot.json').read_bytes(),'pilot JSON')
obs=json.loads(raw)
verify([obs[k] for k in ('heads','tags','reachable','commits_in_window','on_main','on_papers','on_control','new_in_window')]==[966,0,3888,205,5,52,31,0],'pilot counts')
verify(obs['comparison']['interval_seconds']==1000.04 and not any(obs['ref_changes'].values()),'timing')
print('PASS pilot. 966 branches, 0 tags, 3888 reachable, 205 unique in window, 5 / 52 / 31 by branch, 0 endpoint differences')
sp.run([sys.executable,'-B',str(daily/'test_observe.py')],check=True)

