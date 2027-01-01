from fractions import Fraction as F
from itertools import product
c,d,w=F(-3,4),F(7,32),F(7,64)
def single(x,m): return c*x+d*m,-2*x+c*m
def lags(xs): return sum(a*b for a,b in zip(xs,xs[1:]))
def grouped(xs): return sum(a*b for a,b in zip(xs[::2],xs[1::2]))
N=0
for xs in product([F(-2,3),F(0),F(1,2)],repeat=6):
 for m0 in [F(-3,5),F(0),F(7,9)]:
    m=m0; ys=[]; ms=[m]
    for x in xs:
        y,m=single(x,m);ys.append(y);ms.append(m)
    assert lags(ys)==grouped(ys)+grouped(ys[1:])
    assert 2*lags(ys)+d*ms[-2]*ms[-1]==2*lags(xs)+d*ms[0]*ms[1]
    if m0==0 and lags(xs)==0:
        assert 2*(grouped(ys)+grouped([F(0)]+ys))+d*ms[-2]*ms[-1]==0
    N+=1
print("GroupingCheck arbitrary memory controls",N)
def step(x,m,n,a,b):
    A=c*x+d*m; B=d*n
    M,N=c*n,-2*x+c*m
    assert A*A+w*N*N==x*x+w*m*m
    assert B*B+w*M*M==w*n*n
    return M,N,[A]+a,[B]+b
def finish(m,n,a,b):
    A=sum(x*x for x in a); B=sum(y*y for y in b)
    tailA=d*d*(m*m+c*c*n*n)/(1-c**4)
    tailB=d*d*(n*n+c*c*m*m)/(1-c**4)
    assert tailA+tailB==w*(m*m+n*n)
    assert (1+c*c)*(A-B)+d*d*(m*m-n*n)==(1+c*c)*(A+tailA-B-tailB)
    return A+tailA,B+tailB
def run(xs,m=F(0),n=F(0),a=None,b=None):
    a=[] if a is None else a.copy();b=[] if b is None else b.copy()
    energy=w*(m*m+n*n)+sum(y*y for y in a+b)+sum(x*x for x in xs)
    for i,x in enumerate(xs):
        m,n,a,b=step(x,m,n,a,b)
        assert energy==sum(y*y for y in a+b)+sum(y*y for y in xs[i+1:])+w*(m*m+n*n)
    f=finish(m,n,a,b)
    assert sum(f)==energy
    return m,n,a,b,f
N=0
for xs in product([F(-3,5),F(0),F(2,7)],repeat=6):
    for m,n in [(F(0),F(0)),(F(1,3),F(-2,7)),(F(-1,2),F(1,5))]:
        a,b=([F(1,9)],[F(-2,9)]) if m else ([],[])
        r=run(xs,m,n,a,b)
        if a: assert r[2][-1:]==a and r[3][-1:]==b
        s=run(xs+[0,0] if isinstance(xs,list) else xs+(F(0),F(0)),m,n,a,b)
        assert s[-1]==r[-1]
        if not m and not n:
            t=run((F(0),)+xs)
            assert t[:2]==r[:2] and t[2]==r[2]+[0] and t[3]==r[3]+[0] and t[-1]==r[-1]
        N+=1
print("Twin arbitrary initial memory/archive histories",N)
for gap in range(1,11):
    xs=[F(1)]+[F(0)]*(gap-1)+[F(1)]+[F(0)]*(gap-1)+[F(1)]
    r=run(xs)
    assert r[2][-1]==c and r[3][-2]==-2*d
    print("gap",gap,"complete reduced tail",r[-1])
