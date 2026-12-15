from fractions import Fraction as Q
from itertools import product

def conj(x,mask):
    return tuple((-1)**((i&mask).bit_count())*a for i,a in enumerate(x))

def mul(x,y):
    out=[Q(0)]*4
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            d=i&j
            out[i^j]+=a*b*(-26 if d&1 else 1)*(-2 if d&2 else 1)
    return tuple(out)

def pow_unit(x,n,mask):
    x=conj(x,mask) if n<0 else x
    out=(Q(1),Q(0),Q(0),Q(0))
    for _ in range(abs(n)):
        out=mul(out,x)
    return out

def det(A):
    z=[list(row) for row in A]
    d=Q(1)
    for i in range(len(z)):
        j=next((k for k in range(i,len(z)) if z[k][i]),None)
        if j is None:
            return Q(0)
        if j!=i:
            z[i],z[j]=z[j],z[i]
            d=-d
        d*=z[i][i]
        for j in range(i+1,len(z)):
            b=z[j][i]/z[i][i]
            z[j]=[x-b*y for x,y in zip(z[j],z[i],strict=True)]
    return d

one=(Q(1),Q(0),Q(0),Q(0))
zp=(Q(25,27),Q(2,27),Q(0),Q(0))
zm=(Q(7,9),Q(0),Q(4,9),Q(0))
assert mul(zp,conj(zp,1))==one and mul(zm,conj(zm,2))==one
assert conj(zp,2)==zp and conj(zm,1)==zm
E=Q(2,27)
cross=-E/2
ls=(E+cross,E-cross)
assert ls==(Q(1,27),Q(1,9))
dd=tuple(l*(1-l) for l in ls)
assert dd==(Q(26,729),Q(8,81))
cs=tuple(1-2*l for l in ls)
assert cs==(zp[0],zm[0])
assert tuple(2*c for c in cs)==(Q(50,27),Q(14,9))
assert all(1<2*c<2 for c in cs)
for c,h in zip(cs,dd,strict=True):
    assert c*c+4*h==1
    assert h>0
p=((cs[0],Q(2)),(-2*dd[0],cs[0]))
q=((cs[1],Q(2)),(-2*dd[1],cs[1]))
pairs=list(product(range(2),repeat=2))
A=[[p[i][k]*q[j][l]-int((i,j)==(k,l)) for k,l in pairs] for i,j in pairs]
delta=det(A)
assert delta!=0
N=18
pows={k:pow_unit(zp,k,1) for k in range(-N,N+1)}
mows={k:pow_unit(zm,k,2) for k in range(-N,N+1)}
for m,n in product(range(-N,N+1),repeat=2):
    combo=mul(pows[m],mows[n])
    assert (combo==one)==(m==n==0)
    assert conj(combo,1)==mul(pows[-m],mows[n])
    assert conj(combo,2)==mul(pows[m],mows[-n])
    assert mul(combo,conj(combo,3))==one
print('Mixed-pairing fixed-space determinant:',delta)
print(f'{(2*N+1)**2} exact character fixtures, each with relation, two sign automorphisms and modulus checks.')
