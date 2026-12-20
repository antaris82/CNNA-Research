from fractions import Fraction as Q
from itertools import product

zero = Q(0)

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))

def neg(x):
    return tuple(-a for a in x)

def dot(x,y):
    return sum((a*b for a,b in zip(x,y)),zero)

def M(x):
    return (x[0],zero,zero)

def C(x):
    return (zero,-x[1],x[2])

def U(x,a):
    return add(M(x),C(a)),add(C(x),M(a))

def sqdist(x,y):
    d = add(x,neg(y))
    return dot(d,d)

grid = [Q(-1),Q(-1,3),zero,Q(1,2),Q(1)]
points = list(product(grid,repeat=3))
checks = 0
for x in points:
    dx = sqdist(x,M(x))
    assert dx == dot(C(x),C(x))
    checks += 1
    for a in points:
        y,b = U(x,a)
        assert U(y,b) == (x,a)
        assert dot(x,x)+dot(a,a) == dot(y,y)+dot(b,b)
        assert M(y) == M(x) and M(b) == M(a)
        checks += 4
    z = (zero,)*3
    assert sqdist(U(*U(x,z))[0], M(M(x))) == dx
    checks += 1
print(f'Finite rational orthogonal split: {checks} exact checks')

checks = 0
for start, stop, obs0, obsN in product(grid,repeat=4):
    a0 = abs(start-obs0)
    drift = abs(obs0-obsN)
    aN = abs(obsN-stop)
    assert abs(start-stop) <= a0+drift+aN
    if obs0 == obsN:
        assert abs(start-stop) <= a0+aN
    checks += 1
# Exact return cannot preserve both endpoint readings more accurately
# than a total budget equal to their gap. Half the gap each is attainable
# if the initially calibrated read is also allowed to be approximate.
assert abs(Q(1)-Q(1,2))+abs(Q(1,2)-zero) == Q(1)
print(f'Scalar noisy-read control: {checks} rational comparisons; midpoint tight')
