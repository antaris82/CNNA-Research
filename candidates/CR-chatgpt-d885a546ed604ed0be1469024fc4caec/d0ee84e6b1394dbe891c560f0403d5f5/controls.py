"""Finite exact arithmetic checks. No external packages or floating-point equality."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
import json

counts = Counter()
def check(name, ok):
    if not ok:
        raise ArithmeticError(name)
    counts[name] += 1
def add(x,y):
    return tuple(a+b for a,b in zip(x,y,strict=True))
def mul(q,x):
    a,b=q
    c,d=x
    return (a*c-b*d,b*c+a*d)
def bar(q):
    return (q[0],-q[1])
def scale(k,x):
    return tuple(k*a for a in x)
def norm(x):
    return sum(a*a for a in x)
def current(u,v):
    return (norm(u)+norm(v),norm(u)-norm(v),*scale(2,mul(u,bar(v))))
def metric(x):
    return x[0]**2-norm(x[1:])
def gap(seq,n,k=1):
    return seq[n+k]**2-seq[n]*seq[n+2*k]
def transfer(p):
    lam=F(p-1,p**3)
    a=1-8*lam*(1-lam)
    w=1-a*a
    return a,w

# Direct quaternion product on the left, tests the sign convention in the embedding.
def left(q,a):
    c,d=q
    x,y,z,t=a
    return (c*x-d*y,c*y+d*x,c*z-d*t,c*t+d*z)
def enc(u,v):
    return (*u,v[0],-v[1])
phases=[(1,0),(0,1),(0,-1),(-1,0),(F(3,5),F(4,5)),(F(4,5),F(3,5)),(F(5,13),-F(12,13))]
coords=list(product(range(-1,2),repeat=2))
for u,v in product(coords,repeat=2):
    j=current(u,v)
    check('null',metric(j)==0)
    for r,s in product(coords,repeat=2):
        wedge=add(mul(u,s),scale(-1,mul(v,r)))
        check('two complex currents',metric(add(j,current(r,s)))==4*norm(wedge))
    for q in phases:
        a,b=mul(q,u),mul(bar(q),v)
        check('left',left(q,enc(u,v))==enc(a,b))
        check('rotation',current(a,b)==(*j[:2],*mul(mul(q,q),j[2:])))
        check('common',current(mul(q,u),mul(q,v))==j)
    for k in (F(1,3),F(1),F(2),F(7,5)):
        g=(k*k+k**-2)/2
        d=(k*k-k**-2)/2
        jj=current(scale(k,u),scale(1/k,v))
        check('boost',jj==(g*j[0]+d*j[1],d*j[0]+g*j[1],*j[2:]))
    for z in phases:
        cells=[(u,v)]
        for n in range(7):
            vec=list(reversed(cells))
            old=vec+[((0,0),(0,0))]
            moved=[((0,0),(0,0))]+vec
            cov=(0,0)
            for x,y in zip(old,moved,strict=True):
                cov=add(cov,add(mul(bar(x[0]),y[0]),mul(bar(x[1]),y[1])))
            mass=sum(norm(a)+norm(b) for a,b in vec)
            diff=sum(norm(add(a,scale(-1,c)))+norm(add(b,scale(-1,d))) for (a,b),(c,d) in zip(old,moved))
            check('raw packet weight',mass==(n+1)*j[0])
            check('signed overlap',cov==scale(n*j[0],z))
            check('increment',diff==2*j[0]+2*n*j[0]*(1-z[0]))
            cells.append(tuple(mul(z,r) for r in cells[-1]))
# In the funded reduction write k=q*K and keep y unscaled. K is the bank divided by q.
for p in (2,3,4,5,8,17,31,64):
    a,w=transfer(p)
    t=a*(1+a)
    # A and M are also measured in units of q. A quarter turn is triggered by the signed inlet.
    A,M,K,y=F(1),F(1),F(0),F(0)
    signals=[]
    for i in [0,1,-1]+[0]*15:
        if i: A,K=-i*K,i*A
        v=a*K-y
        f=w*v+a*i
        K,y=a*v-i,w*K+a*y
        signals.append(f)
        A,M=M,A
    r=signals[3:]
    check('actual excitation',r[0]==w**3 and signals[2]==-a*(1+w)-w*w)
    for n in range(9):
        check('tail',r[n+2]==t*r[n+1]-a*r[n])
        check('one stride',gap(r,n)!=0 and gap(r,n+1)==a*gap(r,n))
        check('two strides',gap(r,n,2)==t*t*gap(r,n) and gap(r,n+2,2)==a*a*gap(r,n,2))
        j=add(current((r[n],0),(r[n+1],0)),current((r[n+2],0),(r[n+3],0)))
        check('non-null sum',metric(j)==4*t*t*gap(r,n)**2>0)
        for gain,offset in ((F(-3,7),7),(3,-1),(0,2)):
            s=[gain*x+offset for x in r]
            h=[b-c for b,c in zip(s[1:],s)]
            check('affine',gap(h,n)==gain*gain*w*gap(r,n))
            check('zero gain',bool(gap(h,n))==bool(gain))
for x,y,u,v,i,f in product(range(-1,2),repeat=6):
    for k in (1,2,3):
        R=[x,y,u]
        I=[v,i,y,x]
        before=norm(R[:k])+norm(I[:k])
        after=norm(([f]+R)[:k])+norm(I[1:k+1])
        check('flux',after-before==f*f-I[0]**2+I[k]**2-R[k-1]**2)
        if I[k]!=0:
            check('outer term necessary',after-before!=f*f-I[0]**2-R[k-1]**2)
print(json.dumps(dict(total=sum(counts.values()),checks=counts),indent=2))
