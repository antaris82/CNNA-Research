# Reproduktion der Markierungs- und Symmetrietests

Verwende einen separaten CNNA-Checkout von `26835d6f1feeec8d0f5b40d8f2da71c259151c50` und Lean 4.35.0. Kopiere die beiden Lean-Dateien und targets.txt aus diesem Ordner in ein leeres Arbeitsverzeichnis außerhalb des Checkout. Lege dort die unten wiedergegebenen Dateien relativ zu diesem Verzeichnis ab. Die Abfragen bleiben eine externe Testeingabe. Die Direktimporte stehen in den Quellen. Das [Quellverzeichnis](evidence/sources.tsv) beschreibt die Erstprüfung auf 12d90fd7.

Im Checkout mit `WORK` als absolutem Pfad zur Arbeitskopie in Bash ausführen.

```bash
set -euo pipefail
export LEAN_NUM_THREADS=2
mapfile -t targets < "$WORK/targets.txt"
lake build "${targets[@]}"
lake env leanchecker -v "${targets[@]}" > "$WORK/checker.log" 2>&1
diff <(sed 's/^replaying //' "$WORK/checker.log" | sort) <(sort "$WORK/targets.txt")
lp="$(lake env printenv LEAN_PATH)"
cd "$WORK"
mkdir lib
export LEAN_PATH="$WORK/lib:$lp"
for target in OmegaMark PreSymmetry
do
    lean -DwarningAsError=true -R . -o "lib/$target.olean" "$target.lean"
    leanchecker -v "$target"
done
lean -DwarningAsError=true CheckResults.lean > axioms.log
```

[44 nachgeprüfte Projektmodule](evidence/checker.log) und [78 Axiomabfragen](evidence/axioms.log) liefern die Vergleichswerte. 43 Abfragen gehören zu den beiden Entwürfen, 35 zu benutzten Projektsätzen. In der Erstprüfung erzeugte Abbildungen und numerische Beispiele haben keinen Beweisstatus.

Für die Vergleichsrechnungen im selben Arbeitsverzeichnis Python 3 ohne Optimierung und für den letzten Aufruf Node.js verwenden. Die HTML-Datei kann separat lokal geöffnet werden. Für den Diagrammtest werden Anzeigeelemente simuliert.

```bash
mkdir -p log
python3 -B tests/check_emission_omega.py
python3 -B tests/logic_modulus.py
python3 -B tests/omega_exterior.py
python3 -B tests/plot_control.py
```

## Dateiinhalte

### CheckResults.lean

SHA-256 `0c8cd92cae8327571b24e728ad794858366d0e0fe6f22ed48bdc61bfbcd9613e`

````lean
import OmegaMark
import PreSymmetry
import Rootless_F0_A0.PrimitiveOmegaCore
import Rootless_Global.G734GreenOverlapAndDtNInverse
import Rootless_Global.G736GreenPathPrefix
import Rootless_Global.G593HaarFiniteEdgeProjection
import Phase3_0115.RegionalCoherence
import Phase3_0115.ResidualCoherence
import Phase3_0116.ResidualEscape
import Phase3_0116.EscapeBank
import Phase3_0154.SharedRecordAutonomousDualInlet
import Phase3_0172.GenesisBilateralBuffer
import Phase3_0175.GenesisExteriorOutlet
import Phase3_0185.GenesisDRPPhaseRelease
import Phase3_0185.GenesisDRPDelayDilation
import Phase3_0185.GenesisDRPReservoirObstruction
import Phase3_0186.GenesisDRPAccessCondition
import Phase3_0189.GenesisDRPExclusiveRecord
import Phase3_0196.GenesisDRPExclusiveDistance
import Phase3_0206.FoilO6RewindBudget
import Phase3_0206.GenesisDRPResidualCoupling
import Phase3_0210.CompressedLeakage
import Phase3_0210.CompressedLeakageDecisions
import Phase3_0212.C109Main
import Phase3_0212.C109Feeder
import Phase3_0213.CL100Selection
import Phase3_0218.CL216CompletionDynamics
import Phase3_0222.CL220RegionalLogic
import Phase3_0228.CL226LateHistoryEnergy
import Phase3_0247.CR56640a52MemoryOrigin
import Phase3_0248.CR3ae22482TrainLedger
import Phase3_0248.CR3ae22482LocalVeto
import Phase3_0105.Memory
import Phase3_0118.RegionalAutonomy
import Phase3_0172.GenesisLateralNamed
import Phase3_0174.GenesisPairedLateralEntry
import Phase3_0184.GenesisDRPProtectedBridge
import Phase3_0185.GenesisDRPReservoirPhase
import Phase3_0212.PassiveLayerSupport
import Phase3_0212.ComplementaryCounter
import Phase3_0212.C109Clock
import Rootless_Global.G548HaarCompletionDiagonal
import TreeAnalysis.ApartnessStrength
import TreeAnalysis.CompletenessScope
#print axioms LocalStar.Rootless.OmegaMark.split
#print axioms LocalStar.Rootless.OmegaMark.antidiagonal
#print axioms LocalStar.Rootless.OmegaMark.head_apart
#print axioms LocalStar.Rootless.OmegaMark.ratio
#print axioms LocalStar.Rootless.OmegaMark.gram_step
#print axioms LocalStar.Rootless.OmegaMark.classify
#print axioms LocalStar.Rootless.OmegaMark.exact_remainder
#print axioms LocalStar.Rootless.OmegaMark.foldHead_scale
#print axioms LocalStar.Rootless.OmegaMark.plain
#print axioms LocalStar.Rootless.OmegaMark.total_scale
#print axioms LocalStar.Rootless.OmegaMark.total_split
#print axioms LocalStar.Rootless.OmegaMark.remove_offset
#print axioms LocalStar.Rootless.OmegaMark.finite_witness
#print axioms LocalStar.Rootless.OmegaMark.unit_witness
#print axioms LocalStar.Rootless.OmegaMark.classify_real
#print axioms LocalStar.Rootless.OmegaMark.neighbor_law
#print axioms LocalStar.Rootless.OmegaMark.balanced_ports
#print axioms LocalStar.Rootless.OmegaMark.dual_mark
#print axioms LocalStar.Rootless.OmegaMark.residual_overlap
#print axioms LocalStar.Rootless.OmegaMark.gap_identity
#print axioms LocalStar.Rootless.OmegaMark.ambiguity_bound
#print axioms LocalStar.Rootless.OmegaMark.common_tail_sharp
#print axioms LocalStar.Rootless.OmegaMark.arm_energy
#print axioms LocalStar.Rootless.OmegaMark.cancel_read
#print axioms LocalStar.Rootless.OmegaMark.arm_fixed
#print axioms LocalStar.Rootless.OmegaMark.arm_cross
#print axioms LocalStar.Rootless.OmegaMark.three_arms
#print axioms PreSymmetry.fixed_orbit
#print axioms PreSymmetry.equal_probes
#print axioms PreSymmetry.no_exclusive
#print axioms PreSymmetry.no_exclusive_history
#print axioms PreSymmetry.orbit_bound
#print axioms PreSymmetry.visible_bound
#print axioms PreSymmetry.no_gap
#print axioms PreSymmetry.no_persistent_gap
#print axioms PreSymmetry.Hidden.swap_twice
#print axioms PreSymmetry.Hidden.reversible
#print axioms PreSymmetry.Hidden.equivar
#print axioms PreSymmetry.Hidden.read_equivar
#print axioms PreSymmetry.Hidden.asymmetric
#print axioms PreSymmetry.Hidden.observed
#print axioms PreSymmetry.Hidden.quiet
#print axioms PreSymmetry.Hidden.stable_exclusive
#print axioms LocalStar.Rootless.r190Green_common_edge_count
#print axioms LocalStar.Rootless.omegaHaarCompletion_complete_of_named
#print axioms LocalStar.Rootless.cnna113_coherence_defect
#print axioms LocalStar.Rootless.cnna_escape_history_actual
#print axioms LocalStar.Rootless.cnna_escape_fixed_cone_readout
#print axioms LocalStar.Rootless.cnna_escape_recovery_readout
#print axioms LocalStar.Rootless.ff_buffer_arm_gram
#print axioms LocalStar.Rootless.ff_buffer_read_same
#print axioms LocalStar.Rootless.ff_buffer_read_cross
#print axioms LocalStar.Rootless.ff_aut_dual_precursor_gram
#print axioms LocalStar.Rootless.ff_outlet_rank_pair
#print axioms LocalStar.Rootless.ff_drp_phase_release_round_armed
#print axioms LocalStar.Rootless.ff_drp_phase_release_round_ready
#print axioms LocalStar.Rootless.ff_drp_phase_release_round_old
#print axioms LocalStar.Rootless.ff_drp_delay_cell_action
#print axioms LocalStar.Rootless.ff_drp_reservoir_confined_no_depletion
#print axioms LocalStar.Rootless.ff_drp_fuel_release_exact_balance
#print axioms LocalStar.Rootless.ff_drp_binary_ternary_fuel_emits_by_phase
#print axioms LocalStar.Rootless.ff_drp_access_fraction_of_global_distance
#print axioms LocalStar.Rootless.ff_drp_linear_records_both
#print axioms LocalStar.Rootless.ff_drp_exclusive_distance_lower
#print axioms LocalStar.Rootless.ff_logic_record_lpo
#print axioms LocalStar.Rootless.ff_logic_record_wlpo
#print axioms LocalStar.Rootless.ff_logic_record_markov
#print axioms LocalStar.Rootless.ff_logic_calibrated_two_positive
#print axioms LocalStar.Rootless.ff_drp_residue_pair_joint_control
#print axioms LocalStar.Rootless.ff_o6_rewind_root_eq_iff
#print axioms LocalStar.Rootless.c109_feeder_register_energies
#print axioms LocalStar.Rootless.c109_doubled_clock
#print axioms LocalStar.Rootless.RegionalLogic.resolve_iff_lpo
#print axioms LocalStar.Rootless.RegionalLogic.witness_iff_markov
#print axioms LocalStar.Rootless.RegionalLogic.decide_iff_wlpo
#print axioms LocalStar.Rootless.LateHistoryEnergy.cauchy_from_budget
#print axioms LocalStar.Rootless.MemoryOrigin.one_origin_two_records
#print axioms LocalStar.Rootless.MemoryOrigin.no_symmetric_choice
````

### tests/check_emission_omega.py

SHA-256 `ca533cc0c00d2e359dca75b2b6e043288ebe2c8d7b6e028c57a4ae6cba78f1e8`

````python
from fractions import Fraction as F
from math import exp, sqrt
from itertools import product


def step(v, c, s, N):
    a, d, m = v
    out = s*d - c*m[0]
    new_d = c*d + s*m[0]
    y = [0, out] + m[1:]
    if N and len(y) > N:
        y[0], y[N] = y[N], y[0]
    return a, new_d, y


def formula(c, s, N, n):
    from math import comb
    out = c**n
    for p in range(1, n//N + 1):
        m = n-p*N
        for j in range(1,min(p,m)+1):
            out += comb(p-1,j-1)*(-c)**(p-j)*s**(2*j)*comb(m,j)*c**(m-j)
    return out


def continuous(g, t, tau):
    from math import comb, factorial
    out = exp(-g*t)
    for p in range(1, int(t/tau)+1):
        u = t-p*tau
        for j in range(1,p+1):
            out += comb(p-1,j-1)*(-1)**(p-j)*exp(-g*u)*(2*g*u)**j/factorial(j)
    return out


def verify():
    exact = 0
    for (c,s), N, (a,d) in product([(F(0),F(1)),(F(3,5),F(4,5)),(F(5,13),F(12,13)),(F(7,25),F(24,25))],range(9),[(1,1),(3,-4),(0,1),(2,0)]):
        v = (a,d,[0])
        for n in range(30):
            _,x,m = v
            m2 = sum(q*q for q in m)
            alpha = formula(c,s,N,n) if N else c**n
            assert x == d*alpha
            assert x*x+m2 == d*d
            for sign in (-1,1):
                assert (a+sign*x)**2 + m2 == a*a+d*d+sign*2*a*d*alpha
            if N and N < n <= 2*N:
                k = n-N
                assert alpha == c**n + k*(1-c*c)*c**(k-1)
            exact += 1
            v=step(v,c,s,N)
    print("rational trajectories checked at",exact,"time points")
    symmetric = 0
    for (c,s), (p,q) in product([(F(0),F(1)),(F(3,5),F(4,5)),(F(5,13),F(12,13))],[(1,0),(0,1),(-1,0),(F(3,5),F(4,5))]):
        for n in range(22):
            a,d = 3, -4
            left=[a*c**n, -a*c**n]
            right=[d*c**n, -d*c**n]
            for j in range(1,n+1):
                u=s*c**(n-j)
                left.extend([a*u,a*u])
                right.extend([d*u*(p-q),d*u*(p+q)])
            assert sum(x*x for x in left)==2*a*a
            assert sum(x*x for x in right)==2*d*d
            assert sum(x*y for x,y in zip(left,right))==2*a*d*(c**(2*n)+p*(1-c**(2*n)))
            symmetric += 1
    print("rational symmetric swaps checked at",symmetric,"time points")
    for N in (8,16,32,64,128,256):
        g=1.0
        tau=1.0
        h=tau/N
        c=exp(-g*h)
        s=sqrt(1-c*c)
        v=(0,1,[0])
        worst = 0.0
        for n in range(4*N+1):
            worst=max(worst,abs(v[1]-continuous(g,n*h,tau)))
            v=step(v,c,s,N)
        print(N,format(worst,'.8g'))
        assert worst < h*h
    print("ok")


if __name__ == "__main__":
    verify()
````

### tests/logic_modulus.py

SHA-256 `e5067666d4cab29475cb238db132fefc674c0f87442722b5c01b4a80b9dcc321`

````python
from fractions import Fraction as F
from itertools import product

def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))

def sq(x, y):
    return sum((a - b) ** 2 for a, b in zip(x, y, strict=True))

def rotate(x, i, u=F(1)):
    a = (3 - u * u) / (3 + u * u)
    b = 2 * u / (3 + u * u)
    group = range(3*i + 1, 3*i + 4)
    t = sum(x[j] for j in group) / 3
    y = list(x)
    y[0] = a * x[0] - 3 * b * t
    for j in group:
        y[j] += b * x[0] + (a - 1) * t
    return y

def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    N = 6
    e = [F(i == 0) for i in range(1 + 3*N)]
    x = [F((i % 5) - 2, i+1) for i in range(len(e))]
    test_count = 0
    for p in product((False, True), repeat=N):
        seq = [e]
        for j in range(N):
            v = seq[-1]
            y = v if any(p[:j+1]) else rotate(v, j)
            assert dot(y, y) == 1
            d = next((k for k in range(j+1) if p[k]), j+1)
            assert y[0] == F(1,2**d)
            seq.append(y)
        for n, v in enumerate(seq):
            for y in seq[n:]:
                assert sq(v,y) == 2*v[0]*(v[0]-y[0]) <= F(2, 4**n)
                test_count += 1
    grid = [F(j,12) for j in range(13)]
    for j in range(N):
        for u in grid:
            y = rotate(x,j,u)
            assert dot(x,x) == dot(y,y)
            assert rotate(y,j,-u) == x
            for w in grid:
                assert sq(rotate(e,j,u),rotate(e,j,w)) == 12*(u-w)**2/((3+u*u)*(3+w*w))
    z_prev = e
    for j in range(N):
        z = e
        for k in reversed(range(j+1)):
            z = rotate(z,k,F(-1))
        assert dot(z,z_prev) == F(1,2)
        assert sq(z,z_prev) == 1
        z_prev = z
    print(f"PASS {test_count} rational tail pairs, {N*len(grid)**2} interpolation pairs, {N*len(grid)} finite inverse tests, {N} adjacent inverse images")

if __name__ == "__main__":
    main()
````

### tests/omega_exterior.py

SHA-256 `983622d38067b7d344828130d87e5f680ed7d034d5e42fea488dfa79ea65c4cb`

````python
from fractions import Fraction as Q
from itertools import product
from math import exp, expm1, log1p
from collections import Counter

def ancestors(word):
    return [word[:j] for j in range(len(word), -1, -1)]

def nearest(x,y):
    i=0
    while i<min(len(x), len(y)) and x[i]==y[i]:
        i+=1
    return i

def dist(x,y):
    return len(x)+len(y)-2*nearest(x,y)

def signed(o,x):
    return Counter({e:int(e in ancestors(x))-int(e in ancestors(o))
                    for e in set(ancestors(x))|set(ancestors(o)) if e})

def difference(a,b):
    return Counter({e:a[e]-b[e] for e in set(a)|set(b)})

def norm(a):
    return sum(map(abs,a.values()))

def dot(x,y):
    return sum((x[z]*y.get(z,0) for z in x), Q(0))

def mark(c,x):
    v={z:c**j for j,z in enumerate(ancestors(x)[:-1])}
    return v,c**len(x)

def check_geometry():
    xs=[()]+[(i,) for i in range(4)]+[(0,i) for i in range(4)]
    xs+=[(0,0,i) for i in range(4)]+[(1,0,9),(1,7000,2,3),(0,9,0,3,7)]
    pairs=0
    for c in [Q(-3,5),Q(0),Q(1,2),Q(3,5),Q(4,5),Q(99,100)]:
        for x,y in product(xs,repeat=2):
            u,ux=mark(c,x)
            v,vy=mark(c,y)
            d=dist(x,y)
            assert (1-c*c)*dot(u,v)+ux*vy==c**d
            assert (1-c*c)*dot(u,u)+ux**2==1
            r=nearest(x,y)
            assert ux*vy==c**(d+2*r)
            for o in ((),(7,),(0,0,2)):
                assert norm(difference(signed(o,x),signed(o,y)))==d
            pairs+=1
    print('compressed Gram and anchor-invariance pairs',pairs)
    rank=0
    for a in product(range(-2,3),repeat=5):
        if not any(a): continue
        def g(m,n):
            return sum(x*y for x,y in zip(a[m:],a[n:]))
        if all(g(m,n)==g(m+n,0) for m in range(6) for n in range(6)):
            assert all(i==0 for i in a[1:])
            rank+=1
    assert rank==4
    print('nonzero finite chains tested',5**5-1,'radial survivors',rank)

def check_cut():
    num=0
    for c,j,H,N in product([Q(1,3), Q(3,5), Q(4,5), Q(8,9)],range(1,6),range(1,14),[1,2,4,9]):
        if H<=j: continue
        x=(0,)*(H-j)+(1,)*j
        y=(0,)*(H-j)+(2,)*j
        u,w=mark(c,x)
        v,z=mark(c,y)
        bad=dot(u,v)/dot(u,u)
        good=(1-c*c)*dot(u,v)+w*z
        assert bad==(c**(2*j)-c**(2*H))/(1-c**(2*H))
        assert 0<=good**N-bad**N<=N*(1-good)*c**(2*H)/(1-c**(2*H))
        assert good**N==c**(2*j*N)
        num+=1
    print('truncation comparisons',num)
    print('N  full  fixedH3  H=sqrt(N)  H=N  H=N^2')
    for n in (16,64,256,1024,4096,16384):
        h=1/n
        def sim(H):
            delta=expm1(-2*h)/expm1(-2*h*H)
            return exp(n*log1p(-delta))
        vs=[sim(3),sim(int(n**0.5)),sim(n),sim(n*n)]
        print(n,*[f'{z:.12g}' for z in [exp(-2),*vs]])
    assert vs[0]<1e-8 and vs[1]<1e-8
    assert abs(vs[2]-exp(-2/(1-exp(-2))))<1e-5
    assert abs(vs[3]-exp(-2))<1e-12

def check_echo():
    c=Q(3,5)
    xs=[(),(0,),(1,),(0,2),(1,2),(1,3,5)]
    def read(o,seq):
        joined=Counter()
        total=0
        for x,y in seq:
            a=difference(signed(o,x),signed(o,y))
            total+=norm(a)
            joined.update(a)
        return c**norm(joined),c**total
    count=0
    for a,b,x,y in product(xs,repeat=4):
        seq=[(a,b),(x,y)]
        result=read((),seq)
        assert result==read((1,2,9),seq)
        assert 1>=result[0]>=result[1]>0
        if a==x and b==y: assert result==(c**(2*dist(a,b)),)*2
        if a==y and b==x: assert result==(1,c**(2*dist(a,b)))
        count+=1
    print('echo and sign controls',count)
    for d,c0 in product(range(7),[Q(0),Q(3,5),Q(1)]):
        p=c0**d
        for r in [Q(0), Q(5,13), Q(1)]:
            chi=r*r+(1-r*r)*p
            assert 0<=chi<=1
            assert (1+chi)/2+(1-chi)/2==1
            assert 1-chi==(1-r*r)*(1-p)
    for b in (2,4,17,100,10000):
        assert (b+b*(b-1)*c*c)/b==1+(b-1)*c*c

if __name__=='__main__':
    check_geometry()
    check_cut()
    check_echo()
````

### tests/plot_control.py

SHA-256 `47d74d1875113f29bae8d1bd911ea1802abf6803d817b31e88d3bb29d657c879`

````python
from pathlib import Path
from decimal import Decimal as D,getcontext
import subprocess,json,itertools
from math import *
getcontext().prec=55
html=Path('output/CNNA_Vor_dem_Detektor.html').read_text()
data=[(g,j,H,n) for g in [.05,1,2] for j in [1,3,6] for n in [1,2,64,65536] for H in [j+1,128,max(j+1,int(ceil(sqrt(n)))),max(j+1,n),max(j+1,n**2)]]
js="""
let width=510;const start={g:1,j:1,h:3,n:6,law:1,t:1},nodes={};
const defaults=()=>Object.entries(start).forEach(([k,v])=>nodes[k].value=v);
const document={getElementById:id=>nodes[id],addEventListener(){}},window={addEventListener(){}};
"""+'for(let k of '+json.dumps(__import__('re').findall(r' id="([^"]+)"',html))+'){nodes[k]={setAttribute(){},getBoundingClientRect:()=>({width}),reset:defaults}}defaults();'+html.split('<script>')[1].split('</script>')[0]+"""
const values="""+json.dumps(data)+""".map(t=>cut(...t));
function output(){return ['full','fixed','growing','same','fresh'].map(id=>by(id).innerHTML)}
const init=output();
let c=0;
for (width of [280,510,820])for(let law of [0.5,1,2])for(let g of [.05,1,2])for(let n of [0,6,16])for(let t of [0,.5,.75,1]){
Object.entries({law,g,j:6,h:7,n,t}).forEach(([k,v])=>nodes[k].value=v);
update();c++;
if(/NaN|undefined|Infinity/.test(JSON.stringify(nodes)))throw 'invalid';
}
by('reset').onclick();
if(JSON.stringify(init)!==JSON.stringify(output()))throw 'reset mismatch';
console.log(JSON.stringify({values,init,c,depth:by('depth').innerHTML,echo:by('echo').innerHTML}));
"""
d=json.loads(subprocess.check_output(['node'],input=js.encode()))
print(d['c'],d['init'])
err=0
for (g,j,H,n),val in zip(data,d['values']):
 c=(-D(str(g))/n).exp()
 exact=float(((c**(2*j)-c**(2*H))/(1-c**(2*H))).ln()*n)
 err=max(err,abs(val-exact)/(1+abs(exact)))
print(len(data),err)
assert err<1e-12
for kk in ('depth','echo'):
 Path('log/'+kk+'.svg').write_text('<svg xmlns="http://www.w3.org/2000/svg" width="820" height="252"><rect width="820" height="252" fill="white"/>'+d[kk]+'</svg>')
````

### output/CNNA_Vor_dem_Detektor.html

SHA-256 `748c3cec10cda9512ce4e1b4ab1cb7bff11caea38cbfe1d507c6a43f9a1c443f`

````html
<!DOCTYPE html>
<html lang="de">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Vor dem Detektor · Kohärenz und Gedächtnis auf Ω</title>
<style>
*{box-sizing:border-box}
:root{--ink:#172e38;--calm:#46606a;--edge:#d4dfdd;--paper:#f6f7f3;--sea:#006c63;--rust:#aa4217;--blue:#5251a1}
body{margin:0;color:var(--ink);background:var(--paper);font:16px/1.49 system-ui,sans-serif}
main{width:min(1200px,94%);margin:0 auto 2em}
header{padding:36px 0 25px;display:flex;align-items:flex-end;justify-content:space-between;gap:12px}
h1,h2{font-family:Georgia,serif;letter-spacing:-.03em;line-height:1.13;font-weight:500;margin:0}
h1{font-size:clamp(2.4em,5vw,4.2em)}
h2{font-size:clamp(1.7em,2.7vw,2.1em)}
p{margin:.65em 0}
header p{max-width:76ch;color:var(--calm);margin-bottom:0}
.over{display:block;color:var(--sea);font-weight:750;letter-spacing:.13em;font-size:.73rem;text-transform:uppercase;margin-bottom:9px}
button,select{font:inherit;font-size:.91rem;cursor:pointer;background:white;color:var(--ink);border:1px solid #9faeae;border-radius:8px;max-width:100%;padding:8px 12px}
button:hover,select:hover{border-color:var(--sea)}
button{flex:none}
.controls,.panels,.cards{display:grid;gap:18px}
.controls{background:#193840;border-radius:14px;padding:17px 24px;color:#effbf9;grid-template-columns:repeat(4,1fr);margin-bottom:18px}
label{font-size:.92em;display:block}
label span{display:flex;align-items:baseline;justify-content:space-between;gap:.2em;flex-wrap:wrap}
output,b,select{font-variant-numeric:tabular-nums}
output{font-size:1.25em;font-weight:700;color:#9ce2d2}
input[type=range]{display:block;width:100%;margin:7px 0 0;accent-color:#70d5be;cursor:pointer;min-height:22px}
.panels{grid-template-columns:repeat(2,minmax(0,1fr));align-items:start}
section{padding:clamp(14px,2.2vw,28px);border:1px solid var(--edge);background:#fff;border-radius:14px}
.lead{font-size:.96em;color:var(--calm);min-height:4.7em}
svg{display:block;width:100%;overflow:visible}
.cards{grid-template-columns:repeat(3,minmax(0,1fr));gap:7px;margin:12px 0}
.card{padding:8px 0;line-height:1.35;border-top:3px solid currentColor;font-size:.82rem}
.card b{display:block;font-size:clamp(1rem,1.8vw,1.32rem);margin-top:5px;line-height:1.34;overflow-wrap:anywhere}
.card sup{font-size:.66em}
.green{color:var(--sea)}.orange{color:var(--rust);border-top-style:dashed}.blue{color:var(--blue);border-top-style:dotted}
.tune{background:#eef4f2;display:flex;min-height:64px;border-radius:8px;padding:10px 12px;gap:12px;align-items:center;justify-content:space-between;flex-wrap:wrap;color:var(--ink)}
.tune input{accent-color:var(--sea);flex:1;min-width:80px;margin:0}
.tune output{color:var(--sea)}
.tune span{gap:9px}
.info{font-size:.92rem;color:var(--calm)}
details{margin-top:14px;border-top:1px solid var(--edge);padding-top:12px;font-size:.93rem}
summary{cursor:pointer;color:var(--sea);font-weight:650}
.math{background:var(--paper);padding:10px 14px;font:1.13em/1.5 Georgia,serif;overflow-wrap:anywhere;border-radius:6px}
footer{padding:12px 4px;color:var(--calm);font-size:.92em}
@media(max-width:910px){.panels{grid-template-columns:1fr}.controls{grid-template-columns:repeat(2,1fr)}.lead{min-height:0}header{padding:18px 0;flex-wrap:wrap}}
@media(max-width:500px){.controls{padding:13px;gap:11px}.controls label{font-size:.82rem}.card{font-size:.78rem}.card b{font-size:.95rem}body{font-size:15px}.tune{gap:6px}}
@media print{body{background:white}button{display:none}.panels{grid-template-columns:1fr 1fr}.controls{color:var(--ink);background:white}.controls output{color:var(--ink)}input{display:none!important}}
</style>
</head>
<body>
<main>
<header>
<div>
<span class="over">CNNA &nbsp; / &nbsp; Modellversuch auf Ω</span>
<h1>Vor dem Detektor</h1>
<p>Wie viel Kohärenz bleibt zwischen zwei Wegen? Beide beginnen mit gleichem Gewicht. Der erste Versuch verändert den sichtbaren Ausschnitt, der zweite die Art des Gedächtnisses.</p>
</div>
<button type="button" id="reset">Zurücksetzen</button>
</header>
<form class="controls" id="settings">
<label><span>Kopplung γ <output id="gout" for="g"></output></span><input id="g" type="range" min="0.05" max="2" step="0.05" value="1"></label>
<label><span>Halber Abstand j <output id="jout" for="j"></output></span><input id="j" type="range" min="1" max="6" value="1"></label>
<label><span>Feste Tiefe H <output id="hout" for="h"></output></span><input id="h" type="range" min="2" max="128" value="3"></label>
<label><span>Zeitschritte N <output id="nout" for="n"></output></span><input id="n" type="range" min="0" max="16" value="6"></label>
</form>
<div class="panels">
<section>
<span class="over">01 &nbsp; / &nbsp; Zeit verfeinern</span>
<h2>Wie weit reicht der Ausschnitt?</h2>
<p class="lead">Die Flugzeit bleibt bei 1. In jedem Schritt entsteht eine frische, unabhängige Spur. Wir vergleichen das vollständige Profil mit zwei abgeschnittenen und jeweils neu normierten Profilen.</p>
<svg id="depth" role="img" aria-label="Kohärenzfaktor am Ende über der Anzahl der Zeitschritte"></svg>
<div class="cards" aria-live="polite">
<div class="card green">Vollständig<b id="full"></b></div>
<div class="card orange">Festes H<b id="fixed"></b></div>
<div class="card blue">Wachsendes H<b id="growing"></b></div>
</div>
<label class="tune">Wie wächst H?
<select id="law">
<option value="1">H ∼ N</option>
<option value="0.5">H ∼ √N</option>
<option value="2">H ∼ N²</option>
</select></label>
<p class="info" id="note"></p>
<details><summary>Geometrie und Grenzwerte</summary>
<p>Die Wege liegen auf gleicher Höhe. Bis zum gemeinsamen Vorfahren sind es je j Kanten, ihr Abstand ist d = 2j. Jede Spur hat ein geometrisches Profil entlang der eingehenden Kanten, mit Amplitudenverhältnis c = exp(−γ/N). Nach j eigenen Kanten beginnt die gemeinsame Folge.</p>
<p>Der normierte Überlapp der unendlichen Profile ist c<sup>d</sup>. Behalten wir auf jeder Seite nur die ersten H Kanten mit H &gt; j, bleiben H − j gemeinsame Kanten. Die Produkte über N unabhängige Spuren ergeben</p>
<p class="math">K<sub>∞</sub> = exp(−γd)<br>K<sub>H</sub> = [(c<sup>d</sup> − c<sup>2H</sup>) / (1 − c<sup>2H</sup>)]<sup>N</sup>.</p>
<p>Bei festem H geht der einzelne Faktor gegen 1 − j/H und das Produkt gegen null. Auch H ∼ √N liefert null. Für H ∼ N gilt der Grenzwert exp[−γd / (1 − exp(−2γ))]. Erst H/N → ∞ ergibt hier den vollständigen Wert. Die wachsende Tiefe ist stets mindestens j + 1 und wird aufgerundet.</p>
<p>Die horizontale Achse zeigt N in Zweierpotenzen. Die Punkte sind diskrete Rechnungen, die Linien verbinden sie zur Orientierung. Die vertikale Skala passt sich dem vollständigen Wert an.</p>
</details>
</section>
<section>
<span class="over">02 &nbsp; / &nbsp; Wege vertauschen</span>
<h2>Kommt die Kohärenz zurück?</h2>
<p class="lead">Beide Umgebungen ergeben ohne Eingriff dieselbe Abnahme. Bei τ = ½ vertauschen wir einmal die Wege. Kann der zweite Abschnitt die erste Spur rückgängig machen?</p>
<svg id="echo" role="img" aria-label="Kohärenzfaktor im Zeitverlauf bei einmaligem Wegtausch"></svg>
<div class="cards" aria-live="polite">
<div class="card green">Gleicher Speicher<b id="same"></b></div>
<div class="card orange">Frische Speicher<b id="fresh"></b></div>
<div class="card blue">Gewichte je Weg<b>½ &nbsp; · &nbsp; ½</b></div>
</div>
<label class="tune"><span>Zeit t <output id="tout" for="t"></output></span><input id="t" type="range" min="0" max="1" step=".01" value="1"></label>
<p class="info" id="echoNote"></p>
<details><summary>Zwei reversible Kopplungen</summary>
<p>Im gemeinsamen Speicher addieren sich die vorzeichenbehafteten Verschiebungen. Der Wegtausch kehrt das Vorzeichen für die zweite Hälfte um. Im Modell mit frischen Speichern bleibt jede frühere Spur getrennt erhalten. Der Tausch erreicht diese Speicher nicht mehr.</p>
<p class="math">K<sub>frisch</sub>(t) = exp(−γdt)<br>K<sub>gemeinsam</sub>(t) = exp(−γd · |∫₀ᵗ s(u) du|)</p>
<p>Bis τ ist s = +1, danach s = −1. Der Betrag des Integrals ist bis zum Tausch t, anschließend |2τ − t|. Der Versuch setzt die vollständigen Profile voraus. Nur γ und j verändern diese Kurven. Die Zeit t wählt die Ablesestelle.</p>
<p>Der gemeinsame Speicher kann als Translation eines normierten einseitigen Exponentialprofils auf der reellen Achse realisiert werden. Sein Überlapp bei relativer Verschiebung x beträgt exp(−γd|x|). Unabhängige Kopien für getrennte Zeitabschnitte multiplizieren die Überlappe. Jede Translation besitzt eine Umkehrung.</p>
</details>
</section>
</div>
<footer><p><strong>Was hier gemessen wird.</strong> K ist die normierte Kohärenz der beiden idealisierten Wege. K = 1 bedeutet volle Interferenzfähigkeit, K nahe null stark unterdrückte Interferenz. Die beiden Gewichte bleiben in beiden Versuchen gleich. Eine einzelne Ortswahl folgt daraus nicht.</p><p>Analytische Modellrechnungen mit dimensionsloser Zeit und gewählten Kopplungen. Es werden keine experimentellen Fullerene-Daten verwendet. Kleine positive Werte erscheinen in wissenschaftlicher Schreibweise.</p></footer>
</main>
<script>
'use strict';
const by=id=>document.getElementById(id), num=id=>Number(by(id).value);
const put=(id,t)=>by(id).textContent=t;
const dec=(x,k=2)=>x.toFixed(k).replace('.',',');
const natural=x=>x.toLocaleString('de-DE');
function fmt(l,html=true){
 if(l>=Math.log(0.001))return dec(Math.exp(l),4);
 let exponent=Math.floor(l/Math.LN10),mantissa=Math.exp(l-exponent*Math.LN10);
 if(mantissa>=9.995){mantissa=1; exponent++}
 return dec(mantissa,2)+(html?' · 10<sup>'+exponent+'</sup>':'e'+exponent);
}
function display(id,l){by(id).innerHTML=fmt(l)}
function cut(g,j,H,N){
 const a=2*g*j/N,b=2*g*H/N;
 const q=Math.expm1(-a)/Math.expm1(-b);
 return N*(q<0.7 ? Math.log1p(-q) :
   -a+Math.log(-Math.expm1(-2*g*(H-j)/N))-Math.log(-Math.expm1(-b)));
}
const sea='#006c63',rust='#aa4217',blue='#5251a1',gray='#50636b';
function chart(id,xmax,ymax,xlabel,xtick,xticks,cur,series,isEcho){
 const el=by(id), w=Math.max(280,Math.round(el.getBoundingClientRect().width)), h=252;
 const left=65,right=w-12,top=28,bottom=h-46;
 const x=i=>left+(right-left)*i/xmax,y=v=>bottom-(bottom-top)*v/ymax;
 const text=(x,y,t,align='start',c=gray)=>'<text x="'+x+'" y="'+y+'" text-anchor="'+align+'" fill="'+c+'" font-size="11.5">'+t+'</text>';
 function line(x1,y1,x2,y2,c,ds=''){return '<line x1="'+x1+'" x2="'+x2+'" y1="'+y1+'" y2="'+y2+'" stroke="'+c+'" stroke-dasharray="'+ds+'"/>'}
 let s=text(1,14,isEcho?'K(t)':'K bei t = 1');
 if(isEcho){s+='<rect x="'+x(.5)+'" width="'+(right-x(.5))+'" y="'+top+'" height="'+(bottom-top)+'" fill="#eff7f3"/>'+text(x(.5),14,'Tausch','middle',sea)}
 for(let i=0;i<=4;i++){
   const k=ymax*i/4;
   s+=line(left,y(k),right,y(k),'#dbe6e3')+text(left-8,y(k)+4,i===0?'0':(isEcho?dec(k):k<.01?k.toExponential(2).replace('.',','):dec(k,3)),'end');
 }
 for(const v of xticks){
   s+=text(x(v),bottom+18,xtick(v),v===xmax?'end':'middle')
 }
 s+=text((left+right)/2,h-4,xlabel,'middle');
 if(isEcho)s+=line(x(.5),top,x(.5),bottom,sea,'4 4');
 s+=line(x(cur),top,x(cur),bottom,gray,'2 3');
 for(const [color,dash,data] of series){
   s+='<polyline points="'+data.map(([i,v])=>x(i)+','+y(v)).join(' ')+'" stroke="'+color+'" stroke-width="2.7" fill="none" stroke-dasharray="'+dash+'" stroke-linecap="round" stroke-linejoin="round"/>';
   if(!isEcho)for(const [i,v] of data)s+='<circle cx="'+x(i)+'" cy="'+y(v)+'" r="2" fill="'+color+'"/>';
   const k=isEcho?Math.round(cur*200):cur;
   s+='<circle cx="'+x(cur)+'" cy="'+y(data[k][1])+'" r="4.3" fill="'+color+'" stroke="white" stroke-width="1.5"/>';
 }
 el.setAttribute('viewBox','0 0 '+w+' '+h);el.innerHTML=s;
}
function update(){
 const g=num('g'),j=num('j'),power=num('law'),r=num('n'),N=2**r,t=num('t'),a=2*g*j;
 by('h').min=j+1;
 const H=num('h'),grows=m=>Math.max(j+1,Math.ceil(m**power));
 put('gout',dec(g));put('jout',j);put('hout',H);put('nout',natural(N));put('tout',dec(t));
 const base=-a, fixed=cut(g,j,H,N), growth=cut(g,j,grows(N),N);
 display('full',base);display('fixed',fixed);display('growing',growth);
 const decay=x=>-a*x, recover=x=>-a*(x<=.5?x:1-x);
 display('same',recover(t));display('fresh',decay(t));
 const limit=power<1?'0':fmt(power===1?-a/(-Math.expm1(-2*g)):-a);
 by('note').innerHTML='Bei N = '+natural(N)+' und Abstand d = '+2*j+' verwendet die wachsende Sicht H = '+natural(grows(N))+'. Ihr Grenzwert für N → ∞ ist '+limit+'. Bei fester Tiefe geht K gegen null.';
 put('echoNote',t<=.5?'Bis einschließlich des Tauschs stimmen beide Kurven überein. Das frühere Verhalten allein unterscheidet die Modelle nicht.':'Nach dem Tausch wächst K im gemeinsamen Speicher wieder an. Nur dort erhält man bei t = 1 die volle Kohärenz zurück.');
 const array=(n,f)=>Array.from({length:n},(_,i)=>f(i));
 chart('depth',16,Math.exp(base),'Schritte N · logarithmisch',u=>'2'+String(u).split('').map(v=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[v]).join(''),[0,4,8,12,16],r,[
  [sea,'',array(17,i=>[i,Math.exp(base)])],
  [rust,'7 5',array(17,i=>[i,Math.exp(cut(g,j,H,2**i))])],
  [blue,'1 5',array(17,i=>[i,Math.exp(cut(g,j,grows(2**i),2**i))])]
 ],false);
 chart('echo',1,1,'Zeit t',v=>dec(v),[0,.25,.5,.75,1],t,[
  [sea,'',array(201,i=>[i/200,Math.exp(recover(i/200))])],
  [rust,'7 5',array(201,i=>[i/200,Math.exp(decay(i/200))])]
 ],true)
}
document.addEventListener('input',update);window.addEventListener('resize',update);
by('reset').onclick=()=>{by('h').min=2;by('settings').reset();by('t').value=1;by('law').value=1;update()};
update();
</script>
</body>
</html>
````
