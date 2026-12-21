# Reproduktion der historischen Prüfung

Die drei Programme stehen hier als Quelltext. Für eine Wiederholung den Inhalt jedes Python-Blocks einschließlich des letzten Zeilenumbruchs als UTF-8 mit LF unter dem angegebenen Namen in ein separates Arbeitsverzeichnis kopieren. Dazu die unveränderten Dateien `targets.txt` und `lean/*.lean` mit der gleichen Verzeichnisstruktur legen. Die Prüfsummen beziehen sich auf die einzelnen Skripte ohne die Markdown-Begrenzungen.

Ein zweiter, sauberer Checkout von CNNA auf `4d5c3f68c912aa726094521cb64f10abf39e5e00` liefert die Importe. Die Variable `CNNA` bezeichnet den absoluten Pfad zu diesem Checkout. `OUT` bezeichnet ein neues Verzeichnis außerhalb des Checkout. Benötigt werden Lean und Lake 4.35.0 im Suchpfad sowie Python 3 mit NumPy und SciPy für die Vergleichsrechnung. Im Arbeitsverzeichnis ausführen.

```bash
set -eu
test "$(git -C "$CNNA" rev-parse HEAD)" = 4d5c3f68c912aa726094521cb64f10abf39e5e00
python3 -B replay.py "$CNNA" "$OUT"
python3 -B kernel.py "$CNNA" "$OUT"
OPENBLAS_NUM_THREADS=1 python3 -B controls.py
```

Der erste Lauf prüft den Indexbaum und die verfolgten Arbeitsdateien, verwendet den Lake-Build für 31 Ziele und kompiliert die acht Entwürfe. Der zweite Lauf liest das aktuelle Ergebnis aus `OUT`, kontrolliert die Quellhashes und ruft den Lean-Checker auf. Die ersten beiden Programme verwenden den festgelegten historischen Quellbaum. Der letzte Lauf ist davon unabhängig. Er schreibt `Sichtweite.csv` in das Verzeichnis von `controls.py`. Die eingecheckte Tabelle verwendet LF. Gleitkommawerte vor dem Vergleich nach den im Programm angegebenen Toleranzen prüfen.

## replay.py

SHA-256 `5cfe66deff1b23dd31e2d225ff86c9d766f0c71fb5f0e9e059a2da3a2824eec2`

```python
import os, re, sys, tempfile, subprocess, hashlib, pathlib, json
from pathlib import Path

here=Path(__file__).resolve().parent
repo=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
if out.exists():
    raise SystemExit('Ein neues Ausgabeverzeichnis angeben.')
out.mkdir(parents=True)
def run(cmd,cwd=repo,env=None,log=None):
    r=subprocess.run(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if log is not None:
        (out/log).write_text(r.stdout)
    if r.returncode:
        raise SystemExit(f'Fehler {cmd[0]} (Exit {r.returncode})\n'+r.stdout[-3000:])
    return r.stdout.strip()
def test(cond,hint):
    if not cond:
        raise SystemExit(hint)
def tree():
    test(run(['git','diff','--name-only'])=='','Arbeitskopie weicht vom Index ab')
    t=run(['git','write-tree'])
    test(t=='9e2aec32ee38bf44310e24a1cee6d9371cc01fcb','Abweichender Quellbaum '+t)
    return t
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
t=tree()
version=run(['lean','--version'])
test('4.35.0' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version,'Falsche Lean-Version')
targets=(here/'targets.txt').read_text().splitlines()
res=run(['lake','build',*['+'+m for m in targets]],log='lake.log')
test('Build completed successfully' in res and not re.search('^(?:warning|error):',res,re.M),'Lake-Prüfung fehlgeschlagen')
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),str(repo/'.lake/build/lib/lean')]))
modules=['WaveIntertwiner','SectorRead','FoilSector','SingleDark','OneOrbit','Relations','TwoInputs','TimePair']
report={'source_tree':t,'lean':version,'lake':res.splitlines()[-1],'targets':len(targets),'modules':{}}
for m in modules:
    f=here/'lean'/(m+'.lean')
    src=f.read_text()
    test(not re.search(r'\b(?:sorry|admit|native_decide|axiom|classical|unsafe|partial|implemented_by|sorryAx)\b|\b(?:simp|simpa)\b(?! only)',src),'Quellprüfung '+m)
    names=set(re.findall(r'^theorem (\w+)',src,re.M))
    data=run(['lean','-j2','-DwarningAsError=true','-o',str(out/(m+'.olean')),f.name],here/'lean',env, m+'.log')
    seen=set()
    for line in data.splitlines():
        match=re.fullmatch(r"'LocalStar\.Rootless\."+m+r"\.(\w+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",line)
        test(match is not None,'Unerwartete Ausgabe in '+m+' '+line)
        seen.add(match[1])
        test(set((match[2] or '').split(', '))<={'','propext','Quot.sound'},line)
    test(seen==names and len(names)>0,'Unvollständige Prüfung '+m)
    report['modules'][m]={'sha256':sha(f),'public_theorems':len(names)}
test(t==tree(),'Quellbaum verändert')
report['total_public_theorems']=sum(x['public_theorems'] for x in report['modules'].values())
(out/'result.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
```

## kernel.py

SHA-256 `edcf7a7d8e3d0ecd6e085d90f744918e5bdaff6771de19e5bbce39dabdf168fd`

```python
import os,sys,subprocess,json,hashlib
from pathlib import Path
repo=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
result=json.loads((out/'result.json').read_text())
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),str(repo/'.lake/build/lib/lean')]),LEAN_NUM_THREADS='2')
mods=list(result['modules'])
for mod in mods:
    src=Path(__file__).resolve().parent/'lean'/(mod+'.lean')
    if hashlib.sha256(src.read_bytes()).hexdigest()!=result['modules'][mod]['sha256']:
        raise SystemExit('Quelle geändert: '+mod)
for args,filename in [(['-v',*mods],'kernel.log'),(['--fresh','-v','TimePair'],'TimePair.fresh.log'),(['--fresh','-v','WaveIntertwiner'],'WaveIntertwiner.fresh.log')]:
    with (out/filename).open('w') as stream:
        subprocess.run(['leanchecker',*args],cwd=repo,stdout=stream,stderr=subprocess.STDOUT,env=env,check=True)
    print(filename, 'OK')
```

## controls.py

SHA-256 `507695e8daac7389f2649dded613fe638eb0e898e0e995ef90492a9e73c84372`

```python
from fractions import Fraction as F
import math
import csv
from pathlib import Path
import numpy as np
from scipy.special import jv
from scipy.integrate import quad
from scipy.sparse import diags
from scipy.sparse.linalg import expm_multiply

def check(ok):
    if not ok:
        raise ArithmeticError("Gegenprobe fehlgeschlagen")

def exact():
    cases = 0
    for p in range(2, 18):
        c = 2*F(p-1,p**3) - 1
        d = 1-c*c
        check(d > 0)
        def rotate(x, v):
            return c*x-d*v, x+c*v
        q = [(F(1), F(0))]
        for _ in range(35):
            q.append(rotate(*q[-1]))
        for z in [(1,0),(0,0),(0,1),(3,-4),(-2,5),(5,5)]:
            x,v=map(F,z)
            E=x*x+d*v*v
            table=[]
            for n in range(27):
                check(x*x+d*v*v==E)
                u=x*x-d*v*v
                k=2*x*v
                check(u*u+d*k*k==E*E)
                if z==(1,0):
                    check(u!=0)
                table.append((u,k))
                x,v=rotate(x,v)
            for h in range(1,7):
                a,b=q[2*h]
                check(b!=0)
                for n in range(15):
                    u,k=table[n]
                    y=table[n+h][1]
                    check(y==b*u+a*k)
                    check(table[n+2*h][1]+k==2*a*y)
                    check((y-a*k)**2+d*b*b*k*k==b*b*E*E)
                    cases+=1
    return cases

def double_input():
    cases=0
    for p in range(2,18):
        c=2*F(p-1,p**3)-1
        d=1-c*c
        def rot(z):
            x,v=z
            return c*x-d*v,x+c*v
        for z,w in [((1,0),(0,1)),((0,0),(0,0)),((3,4),(-6,-8)),((1,-3),(5,7))]:
            z,w=tuple(map(F,z)),tuple(map(F,w))
            det=z[0]*w[1]-z[1]*w[0]
            E=z[0]**2+d*z[1]**2+w[0]**2+d*w[1]**2
            for n in range(24):
                x,v=z
                y,u=w
                A=x*x+y*y-d*(v*v+u*u)
                D=2*(x*v+y*u)
                check((E*E-d*D*D)/4==d*det*det+A*A/4)
                check(x*u-y*v==det)
                z,w=rot(z),rot(w)
                cases+=1
    return cases

def weights(q):
    j=np.arange(2,q,dtype=float)
    return np.r_[math.sqrt(1/8),math.sqrt(1/8),np.sqrt((2*j*j-1)/(j*j*(j+1)**2))]

def radial(t):
    n=np.arange(0,math.ceil(2*t+28*t**(1/3)+60))
    u=(n+1)*jv(n+1,2*t)/t
    check(abs(u@u-1)<2e-10)
    if t<=32:
        k=diags([np.ones(len(n)-1),-np.ones(len(n)-1)],[-1,1],format='csr')
        check(np.linalg.norm(expm_multiply(t*k,np.eye(1,len(n))[0])-u)<5e-11)
    return u

def formula(u,q):
    w=weights(q)
    r=1-1/q
    check(abs(w@w-r*r)<2e-12)
    c=w.mean()
    v=np.empty_like(u)
    acc=0.
    for n in reversed(range(len(u))):
        acc=u[n]+c*acc
        v[n]=acc
    powers=r**(2*np.arange(len(u)))
    mask=(u*u)@powers
    proj=r*(v[0]**2+(r*r-q*c*c)*((v[1:]**2)@powers[:-1]))
    check(-1e-12<=proj<=mask+1e-10)
    return mask,proj

def direct(u,q):
    rows=[np.r_[1.,-1.,np.zeros(q-2)]/math.sqrt(2)]
    w=weights(q)
    for _ in range(len(u)-1):
        rows.append(np.kron(rows[-1],w))
    y=[r*a for r,a in zip(rows,u)]
    mask=sum(z@z for z in y)
    s=0.
    child=None
    for z in y[::-1]:
        v=z.copy()
        if child is not None:
            v+=child.reshape(-1,q).mean(axis=1)
        child=v
        matrix=v.reshape(-1,q)
        s+=np.sum((matrix-matrix.mean(axis=1,keepdims=True))**2)
    return mask,(1-1/q)*s

def limit(c):
    return quad(lambda x:2/math.pi*math.sin(x)**2*math.exp(-4*math.sin(x)/c),0,math.pi,epsabs=1e-13)[0]

def main():
    print('Exakte Vergleiche von Zeitpaaren und Rekursion:',exact())
    print("Exakte Summen- und Flächentests:",double_input())
    rng=np.random.default_rng(42)
    err=0.
    for q in range(2,7):
        for _ in range(12):
            u=rng.normal(size=6)
            u/=np.linalg.norm(u)
            err=max(err,float(np.max(np.abs(np.subtract(direct(u,q),formula(u,q))))))
    check(err<1e-12)
    print('60 direkte Kontrollen am endlichen Träger, maximaler Fehler:',err)
    out=[]
    for t in (2,8,32,128,512,2048):
        u=radial(t)
        for label,q,c in [('fest',4,None),('Wurzel',max(2,round(math.sqrt(t))),None),
                          ('linear 1',t,1),('linear 2',2*t,2),('linear 4',4*t,4),
                          ('Potenz 1.5',round(t**1.5),float('inf'))]:
            mask,proj=formula(u,q)
            out.append([label,t,q,mask,proj,limit(c) if c else 0.])
    with Path(__file__).with_name('Sichtweite.csv').open('w',newline='') as f:
        writer=csv.writer(f)
        writer.writerow(['Familie','t','q','Maskenenergie','Harmonische_Energie','Analytischer_Grenzwert'])
        writer.writerows(out)
    print('Radialentwicklung an t=2,8,32 mit dünn besetzter Matrix verglichen.')
    print('Numerische Zeilen',len(out))

if __name__=='__main__':
    main()
```
