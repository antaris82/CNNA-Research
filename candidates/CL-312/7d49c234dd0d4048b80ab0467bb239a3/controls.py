"""Scalar and finite arm controls for the identities; not full Omega simulation."""
from fractions import Fraction as Q
from itertools import product
checks=0
for lam,t,g,l in product([Q(i,64) for i in range(1,9)], [Q(i,8) for i in range(-8,9)], [Q(0),Q(1,3),Q(1),Q(7,2)], [Q(-2),Q(0),Q(3,5)]):
    a=1-8*lam*(1-lam); beta2=16*lam*(1-lam)*(1-2*lam)**2
    assert a*a+beta2==1
    r=beta2*t
    E=lambda z:g*a*a*(1-beta2*z)**2+l
    D=E(-t)-E(t); S=E(-t)+E(t)-2*E(0)
    assert D==4*g*a*a*r
    assert 2*S==r*D
    if D: assert 2*S/D==r
    else: assert g==0 or t==0
    checks+=4
    # Without common baseline the ratio generally fails.
    if g and t:
        changed=E(0)+1
        assert 2*(E(-t)+E(t)-2*changed)!=r*D
        checks+=1
levels=[Q(-1),Q(-1,2),Q(0),Q(1,2),Q(1)]
for xs in product(levels,repeat=4):
    occ=tuple(x*x for x in xs)
    for m in range(5):
        for n in range(m,5):
            R=lambda k:sum(occ[:k]); Qm=lambda k:sum(j*occ[j] for j in range(k))
            assert R(n)-R(m)==sum(occ[m:n])
            assert R(n)-R(m)<=sum(occ[m:])
            assert Qm(m)+m*(R(n)-R(m))<=Qm(n)
            checks+=3
    assert occ[0]+occ[1]==sum(occ[:2]);checks+=1
    assert (2*occ[0])*(2*occ[1])==(2*xs[0]*xs[1])**2;checks+=1
print('Exact scalar/finite-arm assertions',checks)
a=Q(3,4);b=1-a*a;t=Q(1,2);g=Q(7,3);l=Q(4,5)
E=lambda t:g*a*a*(1-b*t)**2+l
D=E(-t)-E(t);S=E(-t)+E(t)-2*E(0)
print('sample +,-,0:',E(t),E(-t),E(0),'D:',D,'S:',S,'2S/D:',2*S/D)
assert 2*S/D==b*t
