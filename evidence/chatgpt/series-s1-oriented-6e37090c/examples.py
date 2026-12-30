"""Exact finite regression cases only. These checks do not prove any limit assertion."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Run Python without optimization.")

def raw(m, n):
    if (m-n) % 2 == 0:
        return F(0)
    return F(1, m-n) + F((-1)**n, m+n+2)

def from_sine(m, n):
    # Unit of measurement is 2/pi. Reflect the integral at pi/2.
    if (m-n) % 2 == 0:
        return F(0)
    def sin_half(k):
        return [0, 1, 0, -1][k % 4]
    integral = F(sin_half(m-n), m-n) - F(sin_half(m+n+2), m+n+2)
    return (-1 if (m-n) % 4 == 3 else 1) * integral

for m, n in product(range(64), repeat=2):
    assert raw(m, n) == from_sine(m, n) == -raw(n, m)
    d = m-n
    if d > 0 and d % 2:
        assert raw(m, n) >= F(1, d) - F(1, d+2) > 0
    if d == 1:
        assert F(4, 5) <= raw(m, n) <= F(4, 3)
assert raw(1, 0) == F(4, 3) and raw(2, 1) == F(4, 5)
assert raw(0, 0) == 0
print("4096 Wold entries, skew symmetry, parity, signs, adjacent extrema")

# A quadratic on the oriented plane. Use rational square discriminants of both signs.
cases = 0
for a, b, d in product((-3, -1, 1, 2), range(-4, 5), (0, 1, -1, 4, -4, 9, -9)):
    c = F(b*b-d, 4*a)
    p = next(k for k in range(4) if k*k == max(d, 0))
    q = next(k for k in range(4) if k*k == max(-d, 0))
    x, y = F(-b+p, 2*a), F(q, 2*a)
    u, v = F(-b-p, 2*a), -y
    assert a*(x+u) == -b and y+v == 0
    assert a*(x*u-y*v) == c and x*v+y*u == 0
    assert ((x,y) == (u,v)) == (d == 0)
    cases += 1
print(cases, "quadratic factorizations including repeated roots and negative leaders")

cases = 0
for degree, radius, k in product(range(1, 13), (1, 2, 3, 10), range(32)):
    e = F(1, 2**(k+2))
    lipschitz = degree * radius**(degree-1)
    tolerance = e**degree / (4*lipschitz)
    next_tolerance = (e/2)**degree / (4*lipschitz)
    assert lipschitz * (tolerance + next_tolerance) < e**degree
    assert 2*e == F(1, 2**(k+1))
    cases += 1
print(cases, "strict error budgets and remaining travel bounds")
