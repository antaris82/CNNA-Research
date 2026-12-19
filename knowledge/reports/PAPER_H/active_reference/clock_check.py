from fractions import Fraction
import numpy as np
from scipy.special import eval_chebyu, roots_legendre

assert Fraction(825, 256) > Fraction(4, 3)**4
assert Fraction(29,36)*Fraction(1,4)-Fraction(7,36) == Fraction(1,144)
assert Fraction(29,36)*Fraction(1,4)-Fraction(7,72) == Fraction(5,48)

def weight(j):
    if j < 2:
        return Fraction(1,8)
    return (1-Fraction(1,j+1))**2-(1-Fraction(1,j))**2

def masses(prefix, n):
    a=Fraction(1)
    p=[]
    for i in range(n):
        w=weight(prefix[i] if i<len(prefix) else 0)
        p.append(a*(1-w))
        a*=w
    assert a<=Fraction(7,36)**n
    assert sum(p)+a==1
    return np.array([float(x) for x in p]), float(a)

def f(n, E):
    return np.maximum(0,4-E**2)**.25 / np.sqrt(np.pi) * eval_chebyu(n,E/2)

def quadrature(d, p, grid, t):
    x,w=roots_legendre(grid)
    e=(x+1)*(2-d)/2
    w=w*(2-d)/2
    a=np.stack([f(n,e) for n in range(len(p))])
    b=np.stack([f(n,e+d) for n in range(len(p))])
    phase_a=np.exp(-1j*e*t)
    phase_b=np.exp(-1j*(e+d)*t)
    val=p @ ((np.conj(a*phase_a)*b*phase_b) @ w)
    return val

count=0
min_c=1.
maxerr=0.
for prefix in [[],[2,0],[4,2,1],[0,2,2,0],[20,5,3],[2]*8]:
    p, tail=masses(prefix,22)
    for d in [1, .9,.75,.5,.125,2**-10,2**-20,1.5,1.9,1.99]:
        c=quadrature(d,p,192,0).real
        c2=quadrature(d,p,384,0).real
        assert abs(c-c2)<4e-6
        if d<=1:
            assert c2-tail>1/144
            if d==1: assert c2-tail>5/48
            min_c=min(min_c,c2)
        for t in [-200.31,0,1.5,13.7,10000.25]:
            got=quadrature(d,p,384,t)
            err=abs(got-c2*np.exp(-1j*d*t))
            assert err<2e-12
            maxerr=max(maxerr,err)
            count+=1
# Exact two-band block comparison; the matrix below is the comparison read,
# not a native Ω detector. The ideal instrument is supplied in this test.
I=np.eye(2)
L=np.array([[0,1],[0,0]],complex)
X=L+L.conj().T
Y=(L-L.conj().T)/1j
assert np.array_equal(X@X,I) and np.array_equal(Y@Y,I)
assert not np.array_equal(X@Y,Y@X)
for a in [0,.5,1,1.8,3]:
    ψ=np.array([1,np.exp(1j*a)])/np.sqrt(2)
    ρ=np.outer(ψ,ψ.conj())
    ρ2=(ρ+X@ρ@X)/2
    assert abs(np.trace(ρ2@L)-np.trace(ρ@L).real)<1e-14
for delta in [1,1.01,2,3.8,16,2**20,2**30+123]:
    n=int(np.floor(np.log2(delta)))
    assert 1<=delta/(2**n)<2
    assert abs(np.exp(-1j*delta/(2**n))-1)>=2*np.sin(.5)-1e-15
print(f'{count} quadrature comparisons; minimum sampled C_d(0) for d<=1 = {min_c:.9f}; maximum complex phase error = {maxerr:.3g}')
print('Exact rational inequality controls and folded two-band matrix checks pass.')
