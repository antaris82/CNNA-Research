from fractions import Fraction as F
from random import Random
from math import isqrt
rng=Random(296)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def norm(a): return sum(x*x for x in a)
def sc(k,a): return tuple(k*x for x in a)
def conj(a): return a[0],-a[1]
def unit(t): return ((1-t*t)/(1+t*t),2*t/(1+t*t))
def sample():
    return sc(F(rng.randint(1,20),rng.randint(1,9)),unit(F(rng.randint(-9,9),rng.randint(1,9))))
def rot(r,l):
    uv=norm(r)*norm(l)
    d=F(isqrt(uv.numerator),isqrt(uv.denominator))
    assert d*d==uv and d>0
    z=sc(1/d,mul(r,l))
    return d,z,mul(z,conj(r)),mul(z,conj(l))
n=0
def check(v):
    global n
    assert v
    n+=1
for _ in range(2400):
    r,l,u,v=[sample() for i in range(4)]
    d,z,r1,l1=rot(r,l)
    e,w,u1,v1=rot(u,v)
    check(norm(z)==1 and norm(w)==1)
    check(norm(r1)==norm(r) and norm(l1)==norm(l))
    check(all(x*y==a*b for x,y,a,b in zip(r,l,r1,l1)))
    check(rot(r1,l1)[2:]==(r,l))
    check(norm(sub(mul(r,l),mul(u,v)))==(d-e)**2+d*e*norm(sub(z,w)))
    delta=min(d,e)
    check(delta**2*norm(sub(z,w))<=norm(sub(mul(r,l),mul(u,v))))
    P=norm(r)*norm(sub(l,v))+norm(sub(r,u))*norm(v)
    check(norm(sub(mul(r,l),mul(u,v)))<=2*P)
    E=max(norm(r),norm(v)); dist=norm(sub(r,u))+norm(sub(l,v))
    check(delta**2*norm(sub(z,w))<=8*E*dist)
    ar=F(isqrt(norm(r).numerator),isqrt(norm(r).denominator)); al=F(isqrt(norm(l).numerator),isqrt(norm(l).denominator))
    au=F(isqrt(norm(u).numerator),isqrt(norm(u).denominator)); av=F(isqrt(norm(v).numerator),isqrt(norm(v).denominator))
    K=max(ar*au/(al*av),al*av/(ar*au),F(1))
    inputD=norm(sub(r,u))+norm(sub(l,v))
    outputD=norm(sub(r1,u1))+norm(sub(l1,v1))
    check(outputD<=K*inputD and inputD<=K*outputD)
    check(r1==sc(F(isqrt(norm(r).numerator),isqrt(norm(r).denominator))/F(isqrt(norm(l).numerator),isqrt(norm(l).denominator)),l))
    check(l1==sc(F(isqrt(norm(l).numerator),isqrt(norm(l).denominator))/F(isqrt(norm(r).numerator),isqrt(norm(r).denominator)),r))
# Exact one-sided directional rays; use rational amplitude approximations to
# the analytic (3/4, 7/8) fixed output weights, with a common donor.
# Two rational unit directions give exact distinct weights; input tends to same point.
l=(F(1),F(1))
# choose rational directions with squared first amplitude >1/2
rA=unit(F(1,10));rB=unit(F(1,5))
for i in range(1,101):
    k=F(1,2**i)
    # norm l =2, sqrt2 irrational; only compute transferred squared read
    a,b=norm(sc(k,rA)),norm(sc(k,rB))
    check(a==b==k*k)
    outA=norm(l)*rA[0]**2;outB=norm(l)*rB[0]**2
    check(outA>outB and outA-outB==2*(rA[0]**2-rB[0]**2))
print(f'{n} exact rational predicates PASS')
