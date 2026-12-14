from fractions import Fraction as F
from itertools import product
import json, math

def mul(z,w):
    a,b=z;c,d=w;return a*c-b*d,a*d+b*c

def conj(z):return z[0],-z[1]
def sq(z):return z[0]**2+z[1]**2
def add(z,w):return z[0]+w[0],z[1]+w[1]
def scale(a,z):return a*z[0],a*z[1]
def sub(z,w):return add(z,scale(-1,w))
rot=[(F(1),F(0)),(F(0),F(1)),(F(-1),F(0)),(F(3,5),F(4,5)),(F(5,13),F(-12,13))]
zs=list(product(map(F,range(-1,2)),repeat=2))
checks=0
for u,v,z,w in product(rot,rot,zs,zs):
    x,y=sq(z),sq(w);k=mul(z,conj(w));k1=mul(mul(u,z),conj(mul(v,w)))
    g=scale(F(1,2),add(k,k1))
    assert x*y-sq(g)==x*y*sq(sub(u,v))/4
    assert sq(k)==x*y
    if u==v:assert k1==k and x*y-sq(g)==0
    if u!=v and x*y:assert x*y-sq(g)>0
    checks+=1
orbit=rot[:3]+[(F(0),F(-1))]
for z,w in product(zs,zs):
    xs=[mul(u,z) for u in orbit];ys=[mul(u,w) for u in orbit]
    assert sum(a[0] for a in xs)==0 and sum(a[1] for a in xs)==0
    assert sum(a[0]*b[0] for a,b in zip(xs,ys))/4==mul(z,conj(w))[0]/2
    assert sum(a[0]*b[1] for a,b in zip(xs,ys))/4==-mul(z,conj(w))[1]/2
A=[(F(1),F(0)),(F(1),F(0)),(F(0),F(1)),(F(0),F(1))]
a,b=F(3,5),F(4,5);C=[(a,b),(a,-b),(b,a),(b,-a)]
def cov(L):return [sum(x*x for x,y in L)/len(L),sum(x*y for x,y in L)/len(L),sum(y*y for x,y in L)/len(L)]
assert cov(A)==cov(C)==[F(1,2),F(0),F(1,2)]
assert sum(x*x*y*y for x,y in A)/4==0
assert sum(x*x*y*y for x,y in C)/4==F(144,625)
rows=[]
for p in [10,30,100,300,1000,10000]:
    u=1/p;v=math.sqrt(1-2/p)/p
    delta=2*(math.asin(u)-math.asin(v))
    for N in [p,p*p,p**3]:
        t=N*delta/2
        amp=abs(math.sin(t)/t / (math.sin(delta/2)/(delta/2)))
        rows.append(dict(p=p,N=N,scaled_gap=p*p*delta,coherence=amp,minor_eigenvalue=(1-amp)/2))
print(json.dumps(dict(exact_two_snapshot_cases=checks,quarter_phase_cases=len(zs)**2,ensemble_cases=2,rows=rows,status='PASS'),indent=2))
