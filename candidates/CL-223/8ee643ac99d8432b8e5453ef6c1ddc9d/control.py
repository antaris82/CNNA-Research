from fractions import Fraction as Q
from itertools import product

def t(x):
    return x[0], -x[1], x[2]

def s(x):
    return x[0], x[1], -x[2]

def add(x, y):
    return tuple(a+b for a, b in zip(x, y))

def neg(x):
    return tuple(-a for a in x)

def half(x):
    return tuple(a/2 for a in x)

def pair(x, y):
    return sum(a*b for a, b in zip(x, y))

z0 = (Q(0),)*3
tests = 0
for x in product((Q(-1), Q(-1, 2), Q(0), Q(1, 2), Q(1)), repeat=3):
    kept = half(add(t(x), s(x)))
    a = half(add(x, neg(t(x))))
    b = half(add(x, neg(s(x))))
    assert add(kept, add(a, b)) == x
    assert (t(kept), s(kept)) == (kept, kept)
    assert (t(a), s(a)) == (neg(a), a)
    assert (t(b), s(b)) == (b, neg(b))
    assert pair(kept, a) == pair(kept, b) == pair(a, b) == 0
    assert pair(x, x) == sum(pair(u, u) for u in (kept, a, b))
    assert (t(x) != neg(x) or s(x) != neg(x) or x == z0)
    tests += 1
q = (Q(1), Q(0), Q(0))
bad = neg
assert bad(bad(q)) == q
assert bad(bad(q)) != bad(q)
assert bad(add(bad(q), neg(q))) != add(bad(q), neg(q))
print("three sign-space reconstruction, orthogonality and energy:", tests, "exact vectors")
print("commuting negatives control: projection identity fails without the displacement premise")
print("CONTROL_PASS (finite fixture only; Lean checks the actual named Omega carrier)")
