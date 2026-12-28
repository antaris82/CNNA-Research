from fractions import Fraction as F
from math import isqrt

def lam(p): return F(p-1,p**3)
def g(p): return lam(p)*(1-lam(p))
def tick_sq(p): return 16*g(p)
def le_sqrt(x,sq): return x<=0 or x*x<=sq
def sqrt_le(sq,x): return x>=0 and sq<=x*x
count = 0
for p in range(2,301):
    L=lam(p); h2=tick_sq(p)
    assert 1 <= p*p*h2 <= 16
    count+=2
    # h^2/4 + (2 L)^2 = 4 L, exact squared normalized tangent error
    assert h2/4+4*L*L==4*L
    count+=1
    alpha2=p*p*h2
    assert 1<=alpha2<=16
    assert le_sqrt(4-4*(F(1,p)+L),alpha2)
    count+=3
for p in range(2,51):
    for q in range(2,101):
        ratio_sq=tick_sq(q)/tick_sq(p)
        coeff=ratio_sq*4*lam(q)
        assert coeff <= F(64*p*p,q**4)
        rat=F(p,q)
        assert sqrt_le(ratio_sq,rat+rat*4*(F(1,p)+lam(p)))
        assert le_sqrt(rat-rat*4*(F(1,q)+lam(q)),ratio_sq)
        count+=3
for n in range(2,51):
    p=n*n
    # actual positive count frequencies on n^-3 scale, sample every growing band
    M=n*n*isqrt(n**3)
    js={1,M,*[max(1,M*i//40) for i in range(1,41)]}
    for j in sorted(js):
        e=F(j,n**3)
        if e*e>n: continue
        raw=F(p)/e
        q=-(-raw.numerator//raw.denominator)
        assert q*q>=n**3 and F(p,q)<=e and e-F(p,q)<=F(1,n)
        rs=tick_sq(q)/tick_sq(p)
        assert rs*4*lam(q) <= F(64,n*n)
        assert sqrt_le(rs,e+F(9,n)) and le_sqrt(e-F(9,n),rs)
        count+=6
print(f'{count} exact rational assertions PASS; no floating point, no physical-time inference')
