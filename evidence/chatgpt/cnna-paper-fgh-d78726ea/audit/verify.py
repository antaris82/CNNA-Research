"""Verify artefact integrity, source correspondence and stored exports. Does not run Lean."""
from pathlib import Path
import csv,sys,gzip,hashlib,collections,re,subprocess,functools,os
base='d78726ea42cc091791aaee126b2063b10414bc37'
audit=Path(__file__).resolve().parent
pkg=audit.parent
root=Path(sys.argv[1]).resolve()
if not __debug__:raise SystemExit('Run without -O')
def rows(name):
 with (audit/(name+'.tsv')).open(encoding='utf-8') as fp:return list(csv.DictReader(fp,delimiter='\t'))
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
@functools.cache
def content(f):return (root/f).read_text(encoding='utf-8')
def doccheck():
 sums=pkg/'SHA256SUMS'
 if not sums.exists():raise RuntimeError('missing SHA256SUMS')
 for ln in sums.read_text().splitlines():
    digest,name=ln.split('  ',1)
    assert sha(pkg/name)==digest,name
if '--prepare' not in sys.argv:doccheck()
assert subprocess.check_output(['git','-C',root,'rev-parse',base+'^{tree}'],text=True).strip()=='39a693c56265b7ee80cfcb910c48dc62fe797dbe'
subprocess.run(['git','-C',root,'merge-base','--is-ancestor',base,'HEAD'],check=True)
assert (root/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.35.0'
a=rows('anchors')
groups=collections.defaultdict(list)
coverage=collections.Counter()
reg={v['module']:v for v in rows('registered')}
fns={x['module']:x for x in rows('closure')}
files={r['path']:r['sha256'] for r in list(reg.values())+list(fns.values())+a}
for p,h in files.items():assert sha(root/p)==h,p
print('SHA256 matches',len(files),'distinct Lean sources, including',len(reg),'registered modules')
# Lexical filter, not an elaborator. Strip nested comments and string literals before checking.
def unquoted(s):
    tok=re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"')
    level=0;last=0;out=[]
    while m:=tok.search(s,last):
        seg=s[last:m.start()]
        out.append(seg if level==0 else '\n'*seg.count('\n'))
        a=m[0]
        if a=='/-':level+=1
        elif a=='-/' and level>0:level-=1
        elif level>0:
            last=m.start()+1
            continue
        out.append(' '+'\n'*a.count('\n'))
        last=m.end()
    out.append(s[last:])
    assert not level
    return ''.join(out)
issues=[]
for m,x in fns.items():
 f=x['path']
 s=content(f)
 imps=re.findall(r'^(?:public |meta )*import (?:all )?([\w.]+)',s,re.M)
 assert [v for v in imps if v in fns]==x['imports'].split(),f
 assert not [k for k in imps if k not in fns and k.split('.')[0] not in ('Lean','Init','Std')],(m,imps)
 if x['layer']=='N':assert all(fns[k]['layer']=='N' for k in x['imports'].split())
 if re.search(r'^(?:public |meta )*import (?:all )?Mathlib',s,re.M):raise ValueError(f)
 for idx,l in enumerate(unquoted(s).splitlines(),1):
    if re.search(r'\b(sorry|admit|native_decide|axiom|Classical\.choice)\b',l.split('--')[0]):issues.append((f,idx,l[:120]))
print('Non-Mathlib closure',len(fns),'lexical hits',len(issues))
for v in issues[:8]:print(v)
assert not issues
native=collections.defaultdict(dict)
proofs=collections.Counter()
for r in a:
 k=r['module']; f=r['path'];l=int(r['line']);n=r['name'];id=r['group'];t=r['layer']
 assert (root/f).is_file()
 source=content(f).splitlines()
 assert re.search(r'\b'+r['kind']+r' +(?:[\w.]+\.)?'+re.escape(n)+r'(?=\s|$|\(|:)',source[l-1]),(id,n)
 assert r['fqn'].split('.')[-1]==n,(id,n)
 if t in 'NM':assert reg[k]['path']==f and reg[k]['sha256']==r['sha256']
 if t=='N':native[r['export_file']][r['fqn']]=[k,r['export_kind'],r['typeHash'],r['valueHash']]
 if t=='C':
    cand=root/Path(*Path(f).parts[:3])
    ax='\n'.join(p.read_text() for p in cand.glob('*axioms.log'))
    matched=[v for v in ax.splitlines() if ("'"+r['fqn']+"'") in v or ('\t'+r['fqn']+'\t') in v]
    if not matched:
        import base64
        for p in cand.glob('*axioms-all-tsv-gzip-base64*.txt'):
            data=gzip.decompress(base64.b64decode(p.read_text())).decode()
            matched.extend(v for v in data.splitlines() if ('\t'+r['fqn']+'\t') in v)
    assert matched,('candidate evidence missing',n)
    for v in matched:
        assert 'does not depend on any axioms' in v or re.search(r'\[(?:(?:propext|Quot.sound)[, ]*)*\]',v),v
    if 'CL-209' in f:
        assert any(z.startswith(k+'\t'+r['sha256']+'\t') for z in (cand/'candidate-kernel-ledger.tsv').read_text().splitlines())
    else:
        assert any(('replaying '+k) in h.read_text() for h in cand.glob('*kernel.log')),k
    proofs[t]+=1
 groups[id].append(r);coverage[t]+=1
for path,nn in native.items():
 assert path
 todo=dict(nn)
 with (gzip.open(root/path,'rt') if path.endswith('.gz') else (root/path).open()) as fp:
    for s in fp:
        if not s.startswith('C\t'):continue
        row=s.split('\t',8)
        if row[1] in todo:
            assert [row[3],row[2],row[6],row[7]]==todo.pop(row[1]),row[1]
    assert not todo,tuple(todo)[:4]
print('Native kernel export matches',coverage['N'],'candidate log matches',proofs['C'])
for paper in 'FGH':
 tex=(pkg/f'CNNA_Paper_{paper}_EN.tex').read_text()
 ids=[x for x in groups if x[0]==paper]
 url=[]
 for id in ids:
    start=tex.index(r'\sources{Lean '+id+'}')
    line=tex[start:].splitlines()[0]
    for r in groups[id]:
        tok=base+'/'+r['path']+r'\#L'+r['line']+'}{'+r['name']+'}'
        assert tok in line,(id,tok)
        url.append(base+'/'+r['path']+'#L'+r['line'])
 assert tex.count(r'\sources{Lean ')==len(ids)
 assert tex.count(r'\src{')==len(url)
 if '--pdf' in sys.argv:
    import fitz
    pdf=fitz.open(pkg/f'CNNA_Paper_{paper}_EN.pdf')
    uris=[ln['uri'] for page in pdf for ln in page.get_links() if 'uri' in ln]
    assert all(any(v.endswith(u) for v in uris) for u in url)
    assert not any('??' in page.get_text() for page in pdf)
    print(paper,len(pdf),'pages, verified PDF links',len(url))
 print(paper,'anchor groups',len(ids),'bindings',len(url))
print('PASS source and artefact checks only. The semantic bridge and the status of each result require independent review.')
