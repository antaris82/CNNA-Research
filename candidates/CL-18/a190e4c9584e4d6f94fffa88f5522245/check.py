"""Independent comparison controls, no Lean or physical-clock verification."""
from fractions import Fraction as F
from math import sqrt, atan2, sin, floor, isqrt
from itertools import product
qchecks=0; fchecks=0
def check(x):
    global qchecks
    assert x
    qchecks+=1
def fc(x):
    global fchecks
    assert x
    fchecks+=1
def native_lam(p): return F(p-1,p**3)
def h2(p):
    l=native_lam(p)
    return 16*l*(1-l)
def rotor(p):
    l=float(native_lam(p))
    sq=4*l*(1-l)
    # a=2λ−1, s=sqrt(4λ(1−λ)), double response
    return atan2(2*(2*l-1)*sqrt(sq),1-2*sq)
def ceil(x): return -(-x.numerator//x.denominator)
for n in (4,5,8,16,32,64,128,256,512):
    P=n*n
    H=sqrt(float(h2(P)))
    check(F(1,P**2)<=h2(P)<=F(16,P**2))
    M=n**2*isqrt(n**3)
    for j in sorted({1,2,n,n*n,n**3,2*n**3,max(1,M//2),M}):
        e=F(j,n**3)
        if e*e>n:continue
        Q=ceil(F(P)/e)
        check(Q*Q>=n**3)
        check(0<=e-F(P,Q)<=F(1,n))
        check(F(1,Q**2)<=h2(Q)<=F(16,Q**2))
        # exact rate error via nonnegative square comparison; rational-only
        r2=h2(Q)/h2(P)
        check(r2<=(e+F(9,n))**2)
        check(r2>=max(F(0),e-F(9,n))**2)
        check(4*native_lam(Q)*r2<=F(64,n*n))
        # Actual double-rotation phase; numerical sanity check only.
        a=rotor(Q)
        for t in (0.,.125,1.,2.5):
            m=floor(t/H)
            dist=2*abs(sin((m*a+t*float(e))/2))
            b=t*(sqrt(290)+2)/n+4/n**1.5
            fc(dist<=b+1e-12)
    # Explicit alternating supplied-frequency one-lane examples.
    e=1 if n%2==0 else 2
    # j=n³ e; n≥4 ensures e²≤n.
    check(F(e*n**3,n**3)==e and e*e<=n)
# Positive resolvent parameter and finite diagonal skew rotation blocks.
# G=e[[0,1],[-1,0]], inverse (λI+G)/(λ²+e²).
for lam,e,u,v in product(map(F,[1,2,3,7]),map(F,[0,1,2,3,9]),map(F,[-3,-1,0,1,5]),map(F,[-2,0,3])):
    den=lam*lam+e*e
    a=(lam*u+e*v)/den;b=(lam*v-e*u)/den
    check(lam*a-e*b==u)
    check(lam*b+e*a==v)
    check(lam*lam*(a*a+b*b)<=u*u+v*v)
print('exact rational controls',qchecks,'PASS')
print('floating phase controls',fchecks,'PASS (illustrations, not proof)')
for n in (64,65,128,129,256,257,512,513):
    e=1 if n%2==0 else 2
    h=sqrt(float(h2(n*n)));q=ceil(F(n*n,e));theta=rotor(q)
    print('alternating n,e,actual angle at t=1,error vs matched group',n,e,f'{floor(1/h)*theta:.8f}',f'{2*abs(sin((floor(1/h)*theta+e)/2)):.8g}')
