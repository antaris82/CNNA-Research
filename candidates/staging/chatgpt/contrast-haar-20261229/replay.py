from pathlib import Path
import re, sys, os, hashlib, subprocess, tempfile, time
r=Path(__file__).resolve().parent
src={p.stem:p for sub in ('deps','lean') for p in (r/sub).glob('*.lean')}
def modules(p):
    return re.findall('^import (\\S+)',p.read_text(),re.M)
order=[]
def visit(m):
    if m not in src or m in order:
        return
    for s in modules(src[m]):
        visit(s)
    order.append(m)
for m in sorted(src):
    visit(m)
roots=sorted({n for p in src.values() for n in modules(p) if n not in src})
if '--targets' in sys.argv:
    print(' '.join('+'+n+':olean' for n in roots))
    sys.exit(0)
out=Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True,parents=True)
os.environ['LEAN_NUM_THREADS']='1'
os.environ['LEAN_PATH']=str(out)+os.pathsep+os.environ['LEAN_PATH']
def run(*a):
    for i in range(5):
        t=subprocess.run(a,cwd=out,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if t.returncode!=-9:
            break
        print('Memory pressure, retry',a[-1],flush=True)
        time.sleep(6)
    if t.returncode:
        print(t.stdout[-1500:])
        raise RuntimeError(a)
    return t.stdout
v=run('lean','--version')
assert '4.35.0' in v
log=out/'kernel.log'
log.write_text(v)
idx=['file\tline\tkind\tdeclaration\tsha256']
names=[]
axs=out/'axioms.log'
axs.write_text('')
for m in order:
    p=src[m]
    data=p.read_text()
    h=hashlib.sha256(p.read_bytes()).hexdigest()
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|partial|Classical|Mathlib)\b',data)
    local=out/p.name
    local.write_bytes(p.read_bytes())
    print('Checking',m,flush=True)
    b=run('lean','-j1','-DElab.async=false','-DwarningAsError=true','-o',m+'.olean',p.name)
    k=run('leanchecker','--verbose',m)
    assert 'replaying '+m in k.splitlines(),k[-300:]
    with log.open('a') as f:
        f.write('lean -j1 -DElab.async=false -DwarningAsError=true -o '+m+'.olean '+p.name+'\n'+b+k)
    if p.parent.name=='deps':
        continue
    ns=[]
    items=[]
    for i,line in enumerate(data.splitlines(),1):
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        if line.startswith('end '):
            ns.pop()
        match=re.match(r'^(theorem|def|structure) (\S+)',line)
        if match:
            name='.'.join(ns+[match[2]])
            items.append(name)
            idx.append('\t'.join([str(p.relative_to(r)),str(i),match[1],name,h]))
    assert len(items)>0 and not ns
    test='import '+m+'\n'+''.join('#print axioms '+n+'\n' for n in items)
    (out/'Ax.lean').write_text(test)
    a=run('lean','-j1','-DElab.async=false','-DwarningAsError=true','Ax.lean')
    with axs.open('a') as f:
        f.write(a)
    for n in items:
        s=re.search("'"+re.escape(n)+"' (?:does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])",a)
        assert s,(n,a[:400])
        assert all(z.strip() in ('','propext','Quot.sound') for z in (s[1] or '').split(','))
    names.extend(items)
(out/'native.tsv').write_text('\n'.join(idx)+'\n')
print('PASS',len(order),'replays',len(names),'new declarations',len(set(names)),'unique')
