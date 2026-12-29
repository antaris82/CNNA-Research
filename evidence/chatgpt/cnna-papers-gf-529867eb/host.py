"""Integrity check and clean serial compilation on the frozen dependency graph."""
import sys,os,subprocess as sp,hashlib,csv,graphlib,json,shutil
from pathlib import Path
assert __debug__
top=Path(__file__).resolve().parent
sys.path.insert(0,str(top))
from probes import targets,probe,digest
a=json.loads((top/'checks/audit.json').read_text())
root=Path(sys.argv[1]).resolve()
if (root/'.git').exists():
    assert sp.check_output(['git','-C',root,'rev-parse','HEAD'],text=True).strip()==a['commit']
def rows(f):
    with open(top/'checks'/(f+'.tsv')) as src:
        return list(csv.DictReader(src,delimiter='\t'))
index={r['module']:r for r in rows('imports')}
names=targets()
assert set(names)=={m for m,r in index.items() if r['cited']=='True'}
assert len(names)==a['used_modules'] and len(index)==a['import_closure']
g={}
for m,r in index.items():
    path=(root/r['path']).resolve()
    assert root in path.parents and digest(path)==r['sha256'],m
    suffix=m.replace('.','/')+'.lean'
    assert r['path'].endswith(suffix)
    g[m]=[]
    for dep in r['imports'].split():
        if dep not in index:assert dep.split('.')[0] in ('Lake','Std','Lean','Init'),dep
        else:
            assert r['layer']=='draft' or index[dep]['layer']=='native'
            g[m].append(dep)
for r in rows('core')+rows('anchors'):
    e=index[r['module']]
    assert r['path']==e['path'] and r['sha256']==e['sha256']
order=tuple(graphlib.TopologicalSorter(g).static_order())
print('Verified',len(order),'sources,',len(names),'targets,',sum(map(len,names.values())),'distinct declarations including the core inventory',flush=True)
if sys.argv[2:]==['--plan']:raise SystemExit(0)
assert len(sys.argv)==3,'Supply a new working directory or --plan'
out=Path(sys.argv[2]).resolve()
assert root not in out.parents and not out.exists()
out.mkdir(parents=True)
lib=out/'objects';lib.mkdir()
logs=out/'logs';logs.mkdir()
scan=out/'probes';scan.mkdir()
os.chdir(root)
assert '4.35.0' in sp.check_output(['lean','--version'],text=True)
prefix=sp.check_output(['lean','--print-prefix'],text=True).strip()
os.environ.update(LEAN_PATH=str(lib)+':'+prefix+'/lib/lean',LEAN_NUM_THREADS='1',MIMALLOC_PURGE_DELAY='0',MIMALLOC_PURGE_DECOMMITS='1',MIMALLOC_ALLOW_LARGE_OS_PAGES='0')
status={}
with open(out/'status.tsv','w') as f:
    print('module','compile','probe','object_sha256',sep='\t',file=f)
    for m in order:
        src=index[m]['path']
        o=lib/(m.replace('.','/')+'.olean')
        o.parent.mkdir(exist_ok=True,parents=True)
        suffix=m.replace('.','/')+'.lean'
        base=src[:-len(suffix)].rstrip('/') or '.'
        code='blocked'
        if all(status[n][0]=='0' for n in g[m]):
            with open(logs/(m+'.txt'),'wb') as l:
                code=str(sp.run(['lean','-j1','-DElab.async=false','-DwarningAsError=true','-R',base,'-o',o,src],stdout=l,stderr=sp.STDOUT).returncode)
        check=probe(m,names[m],scan) if code=='0' and m in names else '-'
        status[m]=(code,check)
        print(m,code,check,digest(o) if code=='0' else '',sep='\t',file=f,flush=True)
        if m in names or code!='0':print(m,code,check,flush=True)
bad=[m for m in order if status[m][0]!='0' or (m in names and status[m][1]!='pass')]
print('Unresolved',bad)
raise SystemExit(int(bool(bad)))
