from fractions import Fraction as Q
from itertools import product

def e0(x):
    return (*x[:3], Q(0))

def d1(x):
    return (*x[:2], Q(0), Q(0))

def first(x):
    return (-x[0], *x[1:])

def second(x):
    return (*x[:3], -x[3])

def sqdist(x, y):
    return sum((a-b)**2 for a, b in zip(x, y))

probe = tuple(map(Q, (1, 1, 0, 0)))
centre = tuple(map(Q, (0, 1, 0, 0)))
left, right = e0(first(probe)), d1(second(probe))
assert sqdist(e0(centre), left) == sqdist(d1(centre), right) == 1
assert all(d1(e0(x)) == d1(x) for x in (probe, centre, left, right))
tested = 0
for a in product((Q(-1), Q(-1, 2), Q(0), Q(1, 2), Q(1)), repeat=4):
    assert first(second(a)) == second(first(a))
    assert first(second(first(second(a)))) == a
    assert sqdist(d1(a), d1(left)) + sqdist(d1(a), right) == 2*(sqdist(d1(a), centre)+1)
    assert max(sqdist(e0(a), left), sqdist(d1(a), right)) >= 1
    tested += 1
assert first(second(probe)) != probe
print("exact projected squared errors at midpoint: 1, 1")
print("commutation, period-two square and lower bound in", tested, "rational test vectors")
print("CONTROL_PASS (finite fixture only; Lean checks the actual named Omega carrier)")
