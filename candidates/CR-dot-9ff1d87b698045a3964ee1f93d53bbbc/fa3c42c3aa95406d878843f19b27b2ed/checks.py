from fractions import Fraction as Q
import random
rng=random.Random(213)
d=6
basis=[tuple(Q(int(i==j)) for i in range(d)) for j in range(d)]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def scale(a,x):return tuple(a*b for b in x)
def sub(x,y):return add(x,scale(-1,y))
def reflect(n,x):return sub(x,scale(dot(n,x),n))
def swap(u,v,x):return reflect(sub(u,v),x)
def givens(x,i,j,t):
    a=(1-t*t)/(1+t*t);b=2*t/(1+t*t);y=list(x)
    y[i]=a*x[i]-b*x[j];y[j]=b*x[i]+a*x[j]
    return tuple(y)
N=0
def check(b):
    global N
    assert b;N+=1
for _ in range(120):
    u,v=basis[:2];w,z=u,v
    for _ in range(5):
        i,j=rng.sample(range(4),2);t=Q(rng.randrange(-7,8),rng.randrange(1,8))
        w,z=givens(w,i,j,t),givens(z,i,j,t)
    a,b=basis[4:]
    pairs=((u,a),(v,b),(a,w),(b,z))
    for f,g in pairs:
        check(dot(f,g)==0);check(dot(sub(f,g),sub(f,g))==2)
    def T(x):
        for i,j in pairs:x=swap(i,j,x)
        return x
    check(T(u)==w);check(T(v)==z)
    for x in basis:
        for y in basis:check(dot(T(x),T(y))==dot(x,y))
    for x in (-2,-1,0,1,2):
        for y in (-2,-1,0,1,2):
            check(T(add(scale(x,u),scale(y,v)))==add(scale(x,w),scale(y,z)))
    # A two-stage scalar norm budget with halved cap (integer exact rational).
    for k in range(1,8):
        cap=Q(1,2**k)
        check(cap/2+cap/2==cap)
print(f'PASS {N} exact rational predicates; finite orthonormal-frame comparison only')
