from fractions import Fraction as Q
from itertools import product

axes = tuple(tuple(Q(i==j) for i in range(3)) for j in range(3))
eye = axes

def dot(x,y):
    return sum((a*b for a,b in zip(x,y)), Q(0))

def transpose(a):
    return tuple(zip(*a))

def mul(a,b):
    return tuple(tuple(dot(row,col) for col in transpose(b)) for row in a)

def app(a,x):
    return tuple(dot(row,x) for row in a)

def refl(u):
    return tuple(tuple(2*a*b-Q(i==j) for j,b in enumerate(u)) for i,a in enumerate(u))

def dist(x,y):
    return sum(((a-b)**2 for a,b in zip(x,y)), Q(0))

checks = 0
for q in range(2, 18):
    t = Q(1,q)
    v = (0, 2*t/(1+t*t),(1-t*t)/(1+t*t))
    C = refl(v)
    # e0 is the selected-row probe; e1 is a fixed off-row probe.
    # A growing family of normals makes the off-row overlap tend to zero.
    w = tuple((axes[0][i]*Q(3,5)+v[i]*Q(4,5)) for i in range(3))
    W = mul(refl(w),C)
    assert app(C,axes[0]) == (-1,0,0)
    P = eye
    for r in range(21):
        assert mul(mul(C,P),C) == transpose(P)
        assert mul(transpose(P),P) == eye
        err = dist(app(P,axes[1]),axes[1])
        assert err <= 4*v[1]**2
        if Q(1,8) >= 4*v[1]**2:
            for d in (Q(1,8),Q(1,4),Q(1,2),Q(1)):
                y = (0,1+d,0)
                if dist(y,app(P,axes[1])) <= Q(1,8):
                    assert dist(y,axes[1]) <= Q(1,2)
                checks += 1
        P = mul(W,P)
        checks += 3

# Two unrelated rows both changed by an involution are not localized at one row.
two_rows = ((Q(-1),Q(0),Q(0)), (Q(0),Q(-1),Q(0)), axes[2])
assert mul(two_rows,two_rows) == eye
assert [dist(app(two_rows,e),e) for e in axes] == [4,4,0]
print(f'{checks} exact rational checks on surrogate powers, reversal and finite thresholds; two-row involution negative control')
