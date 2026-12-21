# Abfragen und Gegenrechnungen zur Zeit

Speichere die folgenden Listings in einer externen Arbeitskopie neben targets.txt und endpoints.txt. Erstprüfung auf 2a715c2a, Wiederholung der Lean-Abfragen auf 26835d6f, jeweils Lean 4.35.0. Starte im separaten Projekt-Checkout mit `WORK` als absolutem Pfad zur Arbeitskopie.

```bash
set -euo pipefail
export LEAN_NUM_THREADS=2
bash "$WORK/check.sh"
cd "$WORK"
export OPENBLAS_NUM_THREADS=1
python3 -B checks.py
python3 -B additional.py
python3 -B temporal.py
```

Die Programme verwenden Python 3 und NumPy. [Einzelne Quellstände](evidence/sources.tsv), [Modulliste](evidence/checker.log) und [Axiomabfragen](evidence/axioms.log) binden die formalen Ergebnisse. Die analytischen Grenzübergänge in der Untersuchung liegen darüber hinaus. Die Rechnungen prüfen endliche Instanzen. `additional.py` enthält den Winkeltest für den bewegten Rand, `temporal.py` die Variation der Zeiteinbettungen.

## Dateiinhalte

### check.sh

SHA-256 `e7ba8a24098f27c79d7219a521e6e6db9b76263b00d268ac382c5f0b6ca5cbac`

````bash
#!/bin/bash
set -euo pipefail
where=$(cd "$(dirname "$0")" && pwd)
mapfile -t targets <"$where/targets.txt"
lake build "${targets[@]}" >"$where/build.log" 2>&1
lake env leanchecker -v "${targets[@]}" >"$where/checker.log" 2>&1
diff <(sed 's/^replaying //' "$where/checker.log"|sort) <(sort "$where/targets.txt")
{
    sed 's/^/import /' "$where/targets.txt"
    printf 'open LocalStar LocalStar.Rootless\n'
    sed 's/^/#print axioms /' "$where/endpoints.txt"
} | lake env lean --stdin >"$where/axioms.log" 2>&1
test "$(grep -c "^'" "$where/axioms.log")" = "$(wc -l <"$where/endpoints.txt")"
if grep -E 'sorryAx|Classical.choice|declaration uses|error:|warning:' "$where/axioms.log" ; then exit 1; fi
tail -1 "$where/build.log"
wc -l "$where/axioms.log"
````

### checks.py

SHA-256 `bf34be2ba3ece4a9913fde0bb5a215d7e62502afaac4b5d2d2ea92bbdbded631`

````python
from fractions import Fraction as F
from itertools import product
from math import sqrt, sin, cos, pi, acos, factorial
import numpy as np

def require(test, *detail):
    if not test:
        raise ArithmeticError(detail)

def geometric(r, count):
    return sum((r**k for k in range(count)), F(0))

def window(b, height):
    return [w for j in range(1, height + 1) for w in product(range(b), repeat=j)]

def signed_read(b, height, q, m):
    rho = F(q - 1, q)
    gain = F(m - q, q * (m - 1))
    first = second = F()
    for w in window(b, height):
        coef = -2 * rho * (int(w[0] == 0) - F(1, q))
        val = coef / q**(len(w) - 1)
        adj = coef * (F(2, m**(len(w) - 1)) - F(1, q**(len(w) - 1)))
        first += (val + int(w == (0,)))**2
        second += (val + int(w == (0,))) * (adj + int(w == (0,)))
    full = 1 - 8 * rho**2 * gain
    coeff = rho**2 * (rho**2 + F(b-1, q*q))
    leak = rho**2 - coeff * geometric(F(b, q*q), height)
    cross = rho**2 * gain - coeff * (geometric(F(b,q*q), height) - geometric(F(b,q*m), height))
    require(1-first == 4*leak and full-second == 4*leak-8*cross, b,height,q,m)
    return 1-first,full,second,full-second

def finite_tests():
    require(len(window(4,3)) == 84)
    k = 0
    for b in range(2,6):
        for height in range(1,6):
            for q in range(b,b+3):
                for m in (q+1,q+3,2*q+1):
                    signed_read(b,height,q,m)
                    k+=1
    print("Rational windows", k)
    for q,m,target in [(4,5,F(-9,6400)),(5,6,F(642304,3515625))]:
        vals = signed_read(4,3,q,m)
        require(vals[-1]==target)
        print("q,m; leak full trimmed difference", q,m,*map(str,vals))
    for L in range(1,9):
        v=signed_read(4,L,4,5)
        require(v[0]==F(9,4**(L+1)))
        require(v[3]==F(27,16)*(F(2,4*5**(L-1))-F(1,3*4**(L-1))))
    print("Height tails",8)

def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def rotation_checks():
    for m in range(5,105):
        mu=F(m-4,4*(m-1))
        d=mu*(1-mu)
        refl_d=[[1,0],[0,-1]]
        refl_e=[[2*mu-1,-2*d],[-2,1-2*mu]]
        W=matmul(refl_d,refl_e)
        G=[[1,0],[0,d]]
        require(matmul(matmul(list(zip(*W)),G),W)==G)
        T=matmul(matmul(W,W),W)
        require(2-2*T[0][0]==F(27*m,(m-1)**3))
        require(T[0][1]**2/d==4*d*(F(6,m-1)+F(9,(m-1)**2))**2)
        require((mu*F(3,4))**2/(d*F(3,16))==F(m-4,m))
    print("Exact three-turn identity, leakage and overlap",100)
    total=0
    largest=0.
    for j in range(15):
        m=1+6*2**j
        mu=(m-4)/(4*(m-1))
        d=mu*(1-mu)
        E=np.array([[mu,-sqrt(d),0.],[-sqrt(d),1-mu,0.],[0.,0.,1.]])
        D=np.diag([1.,0.,0.])
        W=(2*D-np.eye(3))@(2*E-np.eye(3))
        g=sqrt(1-4/m)
        a=np.array([0.,g,2/sqrt(m)])
        b=np.array([1.,0.,0.])
        J=np.outer(a,b)-np.outer(b,a)
        for t in (0.,0.03125,0.5,pi/(2*sqrt(3)),1.,2.,-1.6,4.7):
            n=int(t*2**j)
            v=sqrt(3)*t
            X=np.linalg.matrix_power(W,6*n)
            Y=np.eye(3)+sin(v)*J+(1-cos(v))*(J@J)
            err=np.linalg.norm(X-Y,2)
            limit=(6*sqrt(3)+4.5*abs(t))/(m-1)+sqrt(3)*abs(t)*sqrt(2-2*g)
            require(err<=limit+1e-9,j,t,err,limit)
            largest=max(largest,err/limit)
            total+=1
    print("Grid comparisons (floating point)",total,"max(error/bound)",round(largest,7))

def geometry():
    frames=np.array([[1.,-1.,0.,0.],[1.,1.,-2.,0.],[1.,1.,1.,-3.]])
    frames=frames/np.linalg.norm(frames,axis=1)[:,None]
    worst=0.
    count=0
    for L in [1,2,3]:
        words=window(4,L)
        ulist=[()]+window(4,L-1)
        N=len(words)
        radial=np.array([sqrt(3)*4.**(-len(w)) for w in words])
        z=radial/np.linalg.norm(radial)
        for H in [0,1,2,5,10]:
            roots=[]; tails=[]
            for u in ulist+[(-1,)*j for j in range(1,H+1)]:
                for a in frames:
                    r=np.zeros(N); f=np.zeros(N)
                    for i,w in enumerate(words):
                        if u and u[0]==-1:
                            d=len(w)+len(u)
                            f[i]=sqrt(3)*a[0]*4.**(1-d)
                        elif w[:len(u)]==u and len(w)>len(u):
                            d=len(w)-len(u)
                            if d==1: r[i]=a[w[-1]]
                            else: f[i]=sqrt(3)*a[w[len(u)]]*4.**(1-d)
                    roots.append(r); tails.append(f)
            R,S=np.array(roots).T,np.array(tails).T
            lam=4/5*(1-4.**(-L))*(1-16.**(-H))
            def read(angle):
                return np.eye(N)+(cos(angle)-1)*(R@R.T+S@S.T)+sin(angle)*(R@S.T-S@R.T)
            for theta in (0.,pi/2,pi,1.23456):
                B=read(theta)
                tests=[abs(1-lam*(1-cos(theta)))]
                for h in range(L):
                    tau=4.**(-(L-h-1))
                    tests.extend([abs(1-tau*(1-cos(theta)))]*(3*4**h))
                tests.extend([1.]*(N-len(tests)))
                err=max(abs(np.linalg.svd(B,compute_uv=False)-np.sort(tests)[::-1]))
                r=R[:,0]
                ret=r@(read(2*theta)-B@B)@r
                err=max(err,abs(ret+4.**(1-L)*sin(theta)**2))
                err=max(err,np.linalg.norm(B@z-(1-lam*(1-cos(theta)))*z))
                require(err<1e-12,L,H,theta,err)
                worst=max(worst,err)
                count+=1
    print("All projected singular spectra, return and ancestor checks (floating point)",count,"max error",worst)
    require(F(3,4)*geometric(F(1,16),21)*F(63,64)==F(63,80)*(1-F(1,16)**21))
    require(F(1,16)==3*F(1,4)**3/(1-F(1,4)))
    print("lambda spine =",F(4,5)*F(63,64),"tail root contrast =",F(1,16))

def shift_test():
    def bounds(a,n):
        s=sum(a(k) for k in range(n+1))
        return sorted([s,s+a(n+1)])
    f=bounds(lambda k:F((-4)**k,factorial(k)*factorial(k+1)),18)
    cut=bounds(lambda k:(F(1,2) if k==0 else 0)+F((-1)**k*9**k,2**(k+1)*factorial(2*k)),18)
    require(f[1]<0<cut[0])
    print("Return at t=2, outward-rounded bounds × 10^-14")
    for a,b in (f,cut):
        print(a*10**14//1, -((-b*10**14)//1))
    g=F(1,2)
    require(g*(F(3,2)+g)==1)
    h=1/(F(3,2)+(F(7,16)+F(1,8))*g)
    require(g*F(7,16)+h*F(1,8)==F(527,1824))
    print("Resolvent at 3/2",h,F(527,1824))

def time_test():
    for M in [4,16,64]:
        for r in range(M+1):
            v=[F(1,int(sqrt(M))) if r<=i<r+M else F() for i in range(2*M)]
            p=[sum(v[j:j+M])/int(sqrt(M)) for j in (0,M)]
            require(p==[1-F(r,M),F(r,M)])
            require(1-sum(x*x for x in p)==2*F(r,M)*(1-F(r,M)))
            for s in range(M-r+1):
                a=[(1-F(s,M))*p[0],(1-F(s,M))*p[1]+F(s,M)*p[0],F(s,M)*p[1]]
                y=[1-F(r+s,M),F(r+s,M),0]
                gap=[i-j for i,j in zip(y,a)]
                require(gap==[-F(r*s,M*M)*x for x in (1,-2,1)])
                if r==s==32 and M==64:
                    print("Half-tick missing return squared",sum(x*x for x in gap))
    print("Block-time comparisons",sum((M+1)*(M+2)//2 for M in [4,16,64]))
if __name__=="__main__":
    finite_tests()
    rotation_checks()
    geometry()
    shift_test()
    time_test()
    print("PASS")
````

### additional.py

SHA-256 `4b885bb73ddbd4b78c3d6ea0124c8b835faa2da24e789ac9765cc361af81a06a`

````python
from fractions import Fraction as F
from itertools import product
from math import sqrt,sin,cos,pi
import numpy as np
from checks import require,geometric

def profile(v,w,b,k):
    if w[:len(v)]!=v or len(w)==len(v):return F()
    a=w[len(v):]
    if a[0]>=4 or (k==0 and len(a)>1) or (k>0 and (len(a)==1 or max(a[1:])>=k)):return F()
    return F(b[a[0]],k**(len(a)-1))
def ancestor():
    for k in range(13):
        require((F(9,4)*sum((F(1,16)**i for i in range(1,k+1)),F())+F(3,20)*F(1,16)**k)==F(3,20))
    basis=[[1,-1,0,0],[1,1,-2,0],[1,1,1,-3]]
    n=0
    for v in [(0,),(1,),(3,),(4,),(0,1),(3,4)]:
        for i in [1,2,3]:
            paths=[v+a for a in product(range(7),repeat=i)]
            A=[[profile(u,w,b,k) for w in paths] for u,M in [((),5),(v,7)] for b in basis for k in [0,4,M]]
            for a in A[:9]:
                for b in A[9:]:
                    require(sum(x*y for x,y in zip(a,b))==0,v,i)
                    n+=1
    print("Finite coefficient comparisons between different roots",n)
    print("Ancestor remainder",13)
def hidden():
    n=0
    for j in range(1,65):
        for m in range(2,15):
            L=F(4,5)*(1-F(1,4)**m)*(1-F(1,16)**j)
            require(0<L<1)
            for c,s in [(F(0),F(1)),(F(3,5),F(4,5)),(F(-5,13),F(-12,13))]:
                a,b,d=1/L,(c-1)/(s*L),-1/(1-L)
                y=[]
                for idx in range(9):
                    y.append(L*a+(1-L)*d)
                    a,b=c*a-s*b,s*a+c*b
                require(y[:3]==[0,0,2*(c-1)])
                for i in range(6):
                    require(y[i+3]==(1+2*c)*(y[i+2]-y[i+1])+y[i])
                n+=1
    print("Memory two-read counterexamples and exact recurrences",n)
def moving():
    n=0
    for q in range(2,34):
        rho=F(q-1,q)
        mu=F(1,q*q)
        A=F(q-1,q+1)
        theta0=4*np.arcsin(1/q)
        a,b,d=F(1),F(),F()
        for r in range(q):
            x=a+b*rho**2
            y=d*(-rho*rho/F(q+1))
            C=1+(x-1)/A
            P=(x-1)/(q+1)-y
            require(C*C+P*P/(A**3)==1,q,r,x,y,C,P)
            require(abs(float(C)-cos(theta0*r))<1e-12 and abs(float(P)/float(A)**1.5-sin(theta0*r))<1e-12)
            for _ in range(2):
                a,b,d=-a,-b,2*b+d
                a,b,d=-a,2*a+b+2*d*mu,-d
            n+=1
    print("Moving partner unit circle (exact) and angle (floating point)",n)
ancestor()
hidden()
moving()
print("PASS")
````

### temporal.py

SHA-256 `abbcdabb7d655f1422656fbc5417b48ae98297353154f842a390d8a8338d3f41`

````python
from fractions import Fraction as F
from itertools import product
from math import sqrt
import numpy as np
from checks import window,require

def extend(vector,flat):
    weights=[F(1,2)]*4 if flat else [1,0,0,0]
    return [v*w for v in vector for w in weights]
def dist(v):
    return sum((a-b)**2 for a,b in zip(v+[0],[0]+v))
def time():
    n=0
    for hit in [None,1,2,3,4,5,6]:
        v=[F(1)]
        for j in range(1,8):
            v=extend(v,j!=hit)
            d=dist(v)
            if hit is None or j<hit: require(d==F(2,4**j))
            elif j==hit: require(d==2)
            else: require(d<=F(4,4**(j-hit)))
            n+=1
    print('Single-hit refinement cases',n)
    n=0
    for w in product(range(-2,3),repeat=4):
        e=sum(x*x for x in w)
        if not e: continue
        a=sum(w[i-1]*w[i] for i in range(4))
        require(2*(e-a)==sum((w[i-1]-w[i])**2 for i in range(4)))
        require((e==a)==(len(set(w))==1))
        n+=1
    print('Stationary coefficient comparisons',n)
def weighted():
    b=4
    vertices=window(b,3)
    ix={w:i for i,w in enumerate(vertices)}
    N=len(ix)
    g=[F(1,8),F(1,8),F(7,36),F(17,144)]
    require(sum(g)==F(9,16))
    w=np.sqrt(np.array(g,dtype=float))
    A=np.zeros((N,N)); out=np.zeros((N+1,N))
    for j,u in enumerate(vertices):
        if len(u)==1:out[-1,j]=-w[u[0]]
        else:A[ix[u[:-1]],j]=-w[u[-1]]
        if len(u)<3:
            for i in range(4):A[ix[u+(i,)],j]=w[i]
            out[j,j]=sqrt(1-sum(w*w))
        else:out[j,j]=1
    require(np.max(abs(A+A.T))==0)
    vals=np.linalg.eigvalsh(out.T@out)
    require(max(abs(vals-np.array([7/16]*19+[1]*65)))<1e-14)
    v=np.zeros(N); v[0]=1/sqrt(2); v[1]=-v[0]
    q=v
    for k in range(1,17):
        q=A@q
        value=0. if k%2 else 0.5*(-9/8)**(k//2)
        require(abs(v@q-value)<1e-13)
    print("Compressed shift, 84 eigenvalues and 16 moments (floating point)")
time()
weighted()
print('PASS')
````
