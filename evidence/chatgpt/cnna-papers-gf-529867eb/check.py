"""Recreate the source index and compare live database anchors against the frozen revision."""
import csv,sys,re,subprocess,hashlib,sqlite3,json,gzip,collections
from pathlib import Path
BASE='529867eb90b86d138fa521cac4fa9cb3beb2542d'
HERE=Path(__file__).parent.resolve()
root=Path(sys.argv[1]).resolve(); out=Path(sys.argv[2]).resolve();out.mkdir(exist_ok=True,parents=True)
def git(*a):return subprocess.check_output(['git','-C',root,*a]).decode().strip()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def write(name,rows,cols):
 with (out/name).open('w',newline='',encoding='utf8') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(cols.split());w.writerows(rows)
assert __debug__ and git('rev-parse','HEAD')==BASE and git('diff','--name-only','HEAD')==''
kb=root/'knowledge'
db=sqlite3.connect((kb/'RESEARCH.sqlite').as_uri()+'?mode=ro',uri=True)
def rows(q):return list(db.execute(q))
assert rows('pragma integrity_check')==[('ok',)]
assert not rows('select * from _review_conflicts') and not rows('select * from _review_status where source_matches!=1')
ev={i:json.loads(x) for i,x in db.execute('select id,payload from _review_events')}
for p in (kb/'events').glob('*/*.json'):assert ev.pop(p.stem)==json.loads(p.read_bytes())
assert not ev
h0,end=rows('select * from _review_catalogue_head')[0]
assert sha(kb/'catalogue.sqlite.gz')==h0
chain={p.stem:json.loads(p.read_bytes())['previous'] for p in (kb/'catalogue_events').glob('*/*.json')}
n=len(chain);i=end
while i:i=chain.pop(i)
assert not chain
reg=rows('select module,path,source_sha256,layer from module_queue order by 1')
files={};native={};population=collections.Counter()
for m,p,h,l in reg:
 assert sha(root/p)==h,p
 population[l]+=1
 if l=='native':files[m]=native[m]=p
dir0=next(root.glob('candidates/CR-chatgpt-0b251*/72959abf512d4fa8854b0b30c6661a2d'))
draft={p.stem:str(p.relative_to(root)) for p in sorted(dir0.glob('*.lean'))}
assert not (draft.keys() & native.keys())
files.update(draft)
byname=collections.defaultdict(list)
for m,p in files.items():byname[Path(p).stem].append(m)
tags=[]
for l in (HERE/'anchors.txt').read_text().splitlines():
 k,title,stem,ns=l.split('|')
 if k=='B57' and stem=='StarTriangle':
    assert stem in draft;tags.append((k,title,stem,ns.split())); continue
 assert len(byname[stem])==1,(stem,byname[stem])
 assert ns.strip()
 tags.append((k,title,byname[stem][0],ns.split()))
core=sorted(m for m in native if re.match(r'Phase3_021[245]\.CL11[0-4]',m))
assert len(core)==16
named={m for k,t,m,ns in tags}|set(core)
ax={r[0]:r[1:] for r in rows('select anchor_id,module,line,source_sha256,type_hash,value_hash,kernel_status from anchors')}
registered=collections.defaultdict(dict)
for name,(m,ln,*v) in ax.items():registered[m][name]=ln
kernel={}
for path in [kb/'host0206/environment.tsv.gz',*sorted((kb/'integrations').glob('*/environment_added.tsv'))]:
 with (gzip.open(path,'rt') if path.suffix=='.gz' else path.open()) as f:
    for ls in f:
        if not ls.startswith('C\t'):continue
        row=ls.rstrip('\n').split('\t')
        if row[3] in named:
            assert row[1] not in kernel
            kernel[row[1]]=row
decs={};norm=lambda x:' '.join(x.split())
for m in sorted(named):
 p=root/files[m];s=p.read_text()
 assert not re.search('^import (?:Mathlib|Bridge)[. ]',s,re.M)
 clean=re.sub(r'/-.*?-/|--[^\n]*',lambda m:'\n'*m.group(0).count('\n'),s,flags=re.S)
 assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b',clean),p
 lines=s.splitlines()
 ns=[]
 for j,l in enumerate(lines):
    if l.startswith('namespace '):ns.append(l.split()[1])
    if re.match(r'^end\s+\w',l) and ns:ns.pop()
    r=re.match(r'^(?:noncomputable )?(theorem|lemma|def|abbrev|structure|inductive)\s+([^\s(:{]+)',l)
    if not r:continue
    typ,x=r.groups(); ident='.'.join(ns+[x])
    if (m,x) in decs:continue
    finish=j+1
    while finish<len(lines) and not re.match(r'^(?:[a-zA-Z#@/]|--)',lines[finish]):finish+=1
    while finish>j+1 and not lines[finish-1].strip():finish-=1
    text='\n'.join(lines[j:finish])
    head=norm(text.split(':= by')[0].split(' :=\n')[0] if typ=='theorem' else text)
    decs[m,x]=(ident,typ,j+1,finish,sha(p),head)
def entry(k,title,m,x):
    ident,typ,a,b,h,statement=decs[m,x]
    layer='draft' if m in draft else 'native'
    if layer=='native':
        if ident not in kernel:
            candidates=[n for n,r in kernel.items() if r[3]==m and n.endswith('.'+x)]
            assert len(candidates)==1,(m,x,ident,candidates)
            ident=candidates[0]
        row=kernel[ident];assert row[3]==m
        if ident in ax:
            module,line,digest,th,vh,status=ax[ident];assert module==m and h==digest
            assert th==row[6] and vh==row[7],(m,x,th,vh,row[6:8])
            if int(line)!=a:
                pre='\n'.join((root/files[m]).read_text().splitlines()[int(line)-1:a-1])
                assert int(line)<a and not re.sub(r'/-.*?-/|--[^\n]*','',pre,flags=re.S).strip(),(x,line,a)
    else:row=['']*12
    return (k,title,layer,m,ident,typ,files[m],a,b,h,ident in ax,row[6],row[7],statement)
links=[]
for k,t,m,names in tags:
 for x in names:links.append(entry(k,t,m,x))
allgf=[entry('GF'+str(int(m.split('.CL')[1][:3])-109),'stock',m,x) for m,x in decs if m in core]
fields='id label layer module declaration kind path first last sha256 catalogue_anchor type_hash value_hash source_header'
write('anchors.tsv',links,fields);write('core.tsv',allgf,fields)
used={(m,k) for k,t,m,ns in tags}
found={r[4] for r in links}
pf=rows("""select id,revision,current_release_status,topic,text,scope from _review_catalogue_records where id in ('P56','P62','P93','P133','P143','P145','P148','P149','P150','P151','P152','P153','P154','P159','P165') order by id""")
write('profiles.tsv',pf,'id revision state topic statement scope')
gf=[r[0] for r in pf if r[0] in ['P150','P151','P152','P153','P154'] and r[2]=='released'];assert len(gf)==5
pl=rows("select record_id,anchor_id from record_anchor_links where record_id in ('P150','P151','P152','P153','P154') order by 1,2")
assert set(v for _,v in pl)<=found,[(i,v) for i,v in pl if v not in found]
write('profile_links.tsv',pl,'profile declaration')
changes=[];proofs=[]
for cid,st,receipt,desc,assignee in rows('select id,status,integration_receipt,description,assignee from _review_changes order by id'):
 if cid in ['CL-'+str(z) for z in [53,99,103,105,108,109,*range(110,115),140,159,160,162,167,169,208,218,221,222,223,228,237,300,315,328,329]] or cid.split('-')[-1][:8] in ['89f8fc4f','bb48f6c0','f7c48f21','7349bcdb','0b25114c']:
    changes.append([cid,st,assignee,receipt,desc])
    if receipt and cid in ['CL-53','CL-103','CL-105','CL-108','CL-109','CL-228','CL-237','CL-300','CL-315','CL-110','CL-111','CL-112','CL-113','CL-114','CL-140','CL-160']+['CR-chatgpt-89f8fc4f0e1f4043a58ee4b886ab5c2f','CR-chatgpt-bb48f6c0df6341458ceeb12d5ab2407f']:
        rec=json.loads((root/receipt).read_bytes());assert rec['change_id']==cid
        for path,h in sorted(rec['evidence'].items()):
            assert sha(root/path)==h,(cid,path)
            proofs.append([cid,receipt,sha(root/receipt),rec['build_status'],path,h])
write('changes.tsv',changes,'id state assigned receipt subject')
write('receipts.tsv',proofs,'id receipt receipt_sha256 recorded_status evidence sha256')
def imports(m):return re.findall(r'^(?:(?:public|private|meta) )*import +(?:all +)?([\w.]+)',(root/files[m]).read_text(),re.M)
def closure(ms):
 out=set();todo=list(ms)
 while todo:
    m=todo.pop()
    if m in out:continue
    out.add(m)
    for n in imports(m):
        assert n in files or n.split('.')[0] in ['Lean','Std','Init','Lake'],(m,n)
        if n in files:todo.append(n)
 return out
deps=closure(named)
assert not closure(native.keys() & named) & draft.keys()
write('imports.tsv',[(m,files[m],sha(root/files[m]),'draft' if m in draft else 'native',m in named,' '.join(imports(m))) for m in sorted(deps)],'module path sha256 layer cited imports')
write('research.tsv',[(m,p,sha(root/p),m in named,m in deps,' '.join(imports(m))) for m,p in draft.items()],'module path sha256 cited prerequisite_or_cited imports')
report=dict(commit=BASE,tree=git('rev-parse','HEAD^{tree}'),catalogue=end,deltas=n,events=rows('select count(*) from _review_events')[0][0],registered=population,profiles=gf,profile_links=len(pl),core_modules=len(core),core_declarations=len(allgf),receipts=len(set(r[0] for r in proofs)),files_in_receipts=len(proofs),used_modules=len(named),import_closure=len(deps),distinct=len(found),papers={k:dict(groups=sum(a.startswith(k) for a,*_ in tags),bindings=len({r[4] for r in links if r[0].startswith(k)})) for k in ['R','B']},**{l:len({r[4] for r in links if r[2]==l}) for l in ['native','draft']})
print(json.dumps(report,indent=2));(out/'audit.json').write_text(json.dumps(report,indent=2)+'\n')
