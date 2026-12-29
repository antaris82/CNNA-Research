"""Generate Lean probes in a separate directory. Use a fresh directory for each run."""
import csv,os,sys,subprocess as sp,hashlib,time,re
from pathlib import Path
assert __debug__
here=Path(__file__).resolve().parent
def targets():
    d={}
    for name in ['anchors','core']:
        for r in csv.DictReader(open(here/'checks'/(name+'.tsv')),delimiter='\t'):
            d.setdefault(r['module'],{})[r['declaration']]=1
    return d
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def probe(m,names,out,cache=None):
    f=out/(m+'.lean')
    f.write_text('import '+m+'\nset_option maxRecDepth 20000\n'+''.join(f'#check {n}\n#print axioms {n}\n' for n in names))
    path=m.replace('.','/')+'.olean'
    p=next((Path(d)/path for d in os.environ['LEAN_PATH'].split(':') if (Path(d)/path).is_file()),None)
    if not p:return 'missing'
    mark=out/(m+'.done')
    if mark.exists() and mark.read_text()==digest(p):return 'ready'
    k=out/(m+'.kernel')
    if cache and (cache/(m+'.ok')).is_file() and (cache/(m+'.ok')).read_text()==digest(p):
        k.write_bytes((cache/(m+'.kernel')).read_bytes())
    else:
        with k.open('wb') as l:
            r=sp.run(['leanchecker','--verbose',m],stdout=l,stderr=sp.STDOUT)
        if r.returncode:return 'kernel '+str(r.returncode)
    if 'replaying '+m not in k.read_text():return 'absent'
    a=out/(m+'.log')
    with a.open('wb') as l:
        r=sp.run(['lean','-j1','-DElab.async=false','-DwarningAsError=true','-Dformat.width=100000',str(f)],stdout=l,stderr=sp.STDOUT)
    if r.returncode:return 'probe '+str(r.returncode)
    text=a.read_text()
    passes=set(re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(?:propext|Quot.sound|, )+\])",text,re.M))
    if passes!=set(names):return 'inspect '+repr(set(names)-passes)
    mark.write_text(digest(p))
    return 'pass'
if __name__=='__main__':
    os.environ.update(LEAN_NUM_THREADS="1",MIMALLOC_PURGE_DELAY="0",MIMALLOC_PURGE_DECOMMITS="1",MIMALLOC_ALLOW_LARGE_OS_PAGES="0")
    assert '4.35.0' in sp.check_output(['lean','--version'],text=True)
    out=Path(sys.argv[1]).resolve();out.mkdir(exist_ok=True,parents=True)
    keep=set(sys.argv[2:])
    todo=targets(); assert keep<=set(todo)
    bad=0
    for m,names in todo.items():
        if keep and m not in keep:continue
        status=probe(m,names,out)
        print(m,status,flush=True)
        if status not in ('ready','pass'):bad+=1
    if bad:raise SystemExit(1)
