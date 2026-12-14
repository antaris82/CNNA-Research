from fractions import Fraction as Q
from itertools import product
import random, json
from sympy import symbols, expand

# Finite unit-edge binary hull, includes the empty root and all prefixes.
V=[()]+[x for n in range(1,4) for x in product(range(2),repeat=n)]
E=V[1:]
def dist(x,y):
    n=0
    for a,b in zip(x,y):
        if a!=b: break
        n+=1
    return len(x)+len(y)-2*n
def g(a,x,y): return Q(dist(a,x)+dist(a,y)-dist(x,y),2)
def cut(e,x): return int(x[:len(e)]==e)
def bil(G,q,r): return sum(q[i]*G[i][j]*r[j] for i in range(len(q)) for j in range(len(r)))
variance=0
for a,x,y in product(V,repeat=3):
    A,B,C=g(a,x,x),g(a,x,y),g(a,y,y)
    d=Q(dist(x,y))
    assert A+C-2*B==d
    for w in [Q(0),Q(1,4),Q(1,2),Q(3,4),Q(1)]:
        m=Q(3,2); l=m*w; r=m*(1-w)
        H=l*l*A+2*l*r*B+r*r*C
        assert m*m*(w*A+(1-w)*C)-H==m*m*w*(1-w)*d
        assert m*((A-B)-(B-C))==m*d
        variance+=1
rng=random.Random(14122026)
Gs=[[[g(a,x,y) for y in V] for x in V] for a in V]
flux=0
for _ in range(60):
    q=[Q(rng.randrange(-4,5)) for _ in V]; q[0]-=sum(q)
    r=[Q(rng.randrange(-4,5)) for _ in V]; r[0]-=sum(r)
    ce=sum(sum(q[i]*cut(e,x) for i,x in enumerate(V))*sum(r[i]*cut(e,x) for i,x in enumerate(V)) for e in E)
    for G in Gs:
        assert bil(G,q,r)==ce
        flux+=1
# Grounded full finite hull: exact inverse and rank-one resistance variation.
L=[[Q(0) for _ in E] for _ in E]
for e in E:
    v=[Q(int(x==e)-int(x==e[:-1])) for x in E]
    for i,j in product(range(len(E)),repeat=2): L[i][j]+=v[i]*v[j]
G=[[g((),x,y) for y in E] for x in E]
def mv(A,x): return [sum(a*b for a,b in zip(row,x)) for row in A]
def mm(A,B): return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
I=[[Q(int(i==j)) for j in range(len(E))] for i in range(len(E))]
assert mm(L,G)==I
updates=0
for e in E:
    chi=[Q(cut(e,x)) for x in E]; u=mv(L,chi); z=sum(a*b for a,b in zip(chi,u))
    assert z==1
    for r in [Q(1,2),Q(2),Q(3)]:
        v=[Q(int(x==e)-int(x==e[:-1])) for x in E]
        Gr=[[G[i][j]+(r-1)*chi[i]*chi[j] for j in range(len(E))] for i in range(len(E))]
        Lr=[[L[i][j]+(1/r-1)*v[i]*v[j] for j in range(len(E))] for i in range(len(E))]
        K=[[L[i][j]-(r-1)*u[i]*u[j]/(1+(r-1)*z) for j in range(len(E))] for i in range(len(E))]
        assert K==Lr and mm(K,Gr)==I
        updates+=1
# Unselective edge dephasing = random phase channel. Product kernel a^d.
channels=0
for a in [Q(0),Q(1,3),Q(2,3),Q(1)]:
    for x,y in product(V,repeat=2):
        v=Q(1)
        for e in E:
            z1=1-2*cut(e,x); z2=1-2*cut(e,y)
            c=(1+a)/2+(1-a)/2*z1*z2
            assert c== (1 if z1==z2 else a)
            v*=c
        assert v==a**dist(x,y)
        channels+=1
# Exact rational Cayley feedback on the normalized source chart. hD is an explicit comparison step.
cayley=0
for q in range(2,20):
    for p in range(1,q):
        t=Q(p,q); a=(1-t*t)/(1+t*t); b=2*t/(1+t*t)
        assert a*a+b*b==1
        for hD in [Q(1,8),Q(1,4),Q(1,2)]:
            k=hD*(a*a-b*b)*a*b/2; c=(1-k*k)/(1+k*k); s=2*k/(1+k*k)
            x=c*a+s*b; y=c*b-s*a
            assert x*x+y*y==1 and x>0 and y>0
            assert (x*x>a*a)==(a*a>b*b) and (x*x<a*a)==(a*a<b*b)
            assert x*x*y*y<=a*a*b*b
            cayley+=1
# Same density, different branchwise mean drift. Non-affinity, not actual signalling.
def drift(w): return 2*w*(1-w)*(2*w-1)
assert (Q(2,3)*Q(1,4)+Q(1,3))==Q(1,2)
assert Q(2,3)*drift(Q(1,4))+Q(1,3)*drift(Q(1))==-Q(1,8)
assert (drift(Q(0))+drift(Q(1)))/2==0
# Exact polynomial certificates independent of numerical grids.
a,b,c,d,m,w,x,y,h,u,v=symbols('a b c d m w x y h u v')
checks=[
(m*m*(w*a+(1-w)*c)-((m*w)**2*a+2*m*w*m*(1-w)*b+(m*(1-w))**2*c),m*m*w*(1-w)*(a+c-2*b)),
(m*((a-b)-(b-c)),m*(a+c-2*b)),
(x*(x-x*(x*x+2*y*y))+y*(2*y-y*(x*x+2*y*y)),(x*x+2*y*y)*(1-x*x-y*y)),
((y*y*x)**2+(x*x*y)**2,x*x*y*y*(x*x+y*y)),
(x*((x*x-y*y)*y*y*x)+y*(-(x*x-y*y)*x*x*y),0),
((1-h*h)**2+(2*h)**2,(1+h*h)**2),
((a+b)*u+(a-b)*v,a*(u+v)+b*(u-v)),
]
for l,r in checks: assert expand(l-r)==0
print(json.dumps(dict(green_variance=variance,balanced_flux=flux,weighted_inverse=updates,edge_channels=channels,cayley=cayley,ensemble_counterexample=1,symbolic=len(checks),status='PASS'),indent=2))
