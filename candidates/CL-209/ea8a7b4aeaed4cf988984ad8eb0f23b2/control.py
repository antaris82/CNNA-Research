from fractions import Fraction as F

lam = F(4,125)
h = F(22,125)
assert h*h == lam*(1-lam)
assert 4*h == F(88,125)
q = (2*lam-1,2*h)
assert sum(x*x for x in q)==1

def mul(z,w):
    a,b=z
    c,d=w
    return (a*c-b*d,b*c+a*d)

z=mul(q,q)
assert z == (F(11753,15625),F(-10296,15625))
lag=[(F(1),F(0))]
for _ in range(125):
    lag.append(mul(z,lag[-1]))
coefficient=2*lag[-1][0]

def residue(x,p):
    return x.numerator * pow(x.denominator,-1,p) % p

def sequence(p,top):
    r,s=map(lambda x:residue(x,p),z)
    powv=[(1,0)]
    for _ in range((125*top)//88):
        x,y=powv[-1]
        powv.append(((r*x-s*y)%p,(s*x+r*y)%p))
    return [powv[(125*n)//88][0] for n in range(top+1)]

def det_mod(a,p):
    a=[row.copy() for row in a]
    d=1
    for j in range(len(a)):
        k=next((k for k in range(j,len(a)) if a[k][j]),None)
        if k is None:
            return 0
        if k != j:
            a[j],a[k]=a[k],a[j]
            d=(-d)%p
        pivot=a[j][j]
        d=d*pivot%p
        iv=pow(pivot,-1,p)
        for k in range(j+1,len(a)):
            factor=a[k][j]*iv%p
            if factor:
                a[k][j:]=[(x-factor*y)%p for x,y in zip(a[k][j:],a[j][j:])]
    return d

for p in (1009,1013,1019):
    assert all(p%d for d in range(2,32))
    v=sequence(p,352)
    c=residue(coefficient,p)
    assert all(v[n+176]==(c*v[n+88]-v[n])%p for n in range(177))
    d=det_mod([[v[i+j] for j in range(176)] for i in range(176)],p)
    assert d
    if p==1009:
        assert d==328
    zero=det_mod([[v[i+j] for j in range(177)] for i in range(177)],p)
    assert zero==0
    print(f'PASS signed arity-five Hankel: p={p}, det176={d}, det177={zero}.')
