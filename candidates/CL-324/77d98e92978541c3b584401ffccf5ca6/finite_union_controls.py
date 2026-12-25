from fractions import Fraction as R
from itertools import product
from random import Random
# Independent exact rational checks of the profile-cut identities on circles.
pts=[((1-t*t)/(1+t*t),2*t/(1+t*t)) for t in [R(i,8) for i in range(-16,17)]]
checks=0
for (a,b),(d,q),(x,y) in product(pts[::4],pts[::3],pts):
    if a == 0: continue
    P=a*a+b*b
    d=d  # unit radius
    q=abs(q); B=abs(b)
    assert q*q==P-d*d
    L,U=a*d-B*q,a*d+B*q
    ax=a*x; s=ax+b*y; X=P*x
    D=(ax-d)**2-b*b*(1-x*x)
    assert P*D==(X-L)*(X-U)
    assert (D>0)==(X<L or U<X)
    assert (D<0)==(L<X<U)
    if b*y>=0:
        assert (s<d)==(ax<d and (X<L or U<X))
        assert (d<s)==(d<ax or L<X<U)
    if b*y<=0:
        assert (d<s)==(d<ax and (X<L or U<X))
        assert (s<d)==(ax<d or L<X<U)
    checks+=5
# Independent interval-union measure: recursive intersections vs sorted endpoint cells.
def norm(I): l,u=I; return l,max(l,u)
def cap(A,B): return max(A[0],B[0]),min(A[1],B[1])
def length(I): return max(0,I[1]-I[0])
def ie(l,B=(R(0),R(1))):
    if not l: return R(0)
    I,*rest=l; C=cap(B,I)
    return length(C)+ie(rest,B)-ie(rest,C)
def sortedmeasure(ls):
    e=sorted({R(0),R(1)}|{x for I in ls for x in I})
    return sum((b-a for a,b in zip(e,e[1:]) if any(l<(a+b)/2<u for l,u in ls)),R(0))
rng=Random(324)
vals=[R(i,20) for i in range(21)]
for n in range(1000):
    l=[(rng.choice(vals),rng.choice(vals)) for _ in range(n%8)]
    ll=list(map(norm,l))
    assert ie(ll)==sortedmeasure(l)
    checks+=1
# The outer weak union and inner strict union are equal except at finite endpoints;
# check all recorded cells and endpoints, including degenerate/reversed intervals.
    E=set(x for I in l for x in I)
    for x in vals:
        p=any(a<x<b for a,b in l)
        c=any(a<=x<=b for a,b in ll)
        assert not p or c
        if x not in E: assert p==c
        checks+=1
print(f'PASS {checks} exact rational profile-root and finite-union controls. Finite tests do not prove limiting means or the tail rate.')
