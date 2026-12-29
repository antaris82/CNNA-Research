"""Finite cross-checks for the two statements and for the chosen clock in A.2 II.4."""
from fractions import Fraction as Q
from itertools import product
from math import asin, cos, sin, sqrt, floor

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

chain = order = equality = 0
for m, e, d in product(range(-4, 5), range(4), range(4)):
    for i, j in product(range(-e, e + 1), range(-d, d + 1)):
        b, T = m + i, m + j
        assert abs(b - m) <= e and abs(m - T) <= d and abs(b - T) <= e + d
        chain += 1
for a, c, e, d in product(range(-4, 5), range(-4, 5), range(4), range(4)):
    for i, j in product(range(-e, e + 1), range(-d, d + 1)):
        u, v = a + i, c + j
        if c - a > e + d:
            assert u < v
            order += 1
        if c - a == e + d and u == v:
            equality += 1
assert equality > 0
print("Integer checks, including zero errors:", chain, "chains,", order, "strict separations,",
      equality, "ties on the boundary")

for q in range(2, 10001):
    r = q + 1
    lam = Q(r - q, (q + 1)*(r - 1)) * (1 - Q(1, q**2))
    assert lam == Q(q - 1, q**3)
    h2 = lam*(1 - lam)
    assert q*q*h2 == (1 - Q(1, q))*(1 - lam)
    c = 2*lam - 1
    assert c*c + 4*h2 == 1
    assert (c*c - 4*h2 - 1)**2 + 16*c*c*h2 == 16*h2
    assert c < 0 and h2 > 0
print("Exact rational identities for q = 2..10000: angle, scale, unit norm, squared chord and sign")

states = [(0., 0.), (1., 0.), (0., 1.), (3., -4.), (-0.25, 2.)]
cases = 0
for q in (2, 3, 5, 11, 64, 127, 512, 2048, 10000):
    lam = (q - 1)/q**3
    h = sqrt(lam*(1 - lam))
    delta = 4*h
    angle = 4*asin(sqrt(lam))
    # Multiply the complex response directly, independently of the phase expression.
    R = complex(2*lam - 1, 2*h)
    assert abs(abs(R*R - 1) - delta) <= 2e-15
    for x, y in states:
        z = complex(x,y)
        rate = ((R*R*z).real - x)/delta
        assert abs(rate - (-delta*x/2 + (1 - 2*lam)*y)) < 1e-10
        for t in (0., delta/2, delta, 1., 1.3, 5., 20.):
            m = floor(t/delta)
            if t == delta:
                assert m == 1
            X = x*cos(t) + y*sin(t)
            observed = (R**(2*m)*z).real
            phase_error = delta + t*abs(angle/delta - 1)
            assert abs(angle*m - t) <= phase_error + 1e-12
            assert abs(observed - X) <= abs(z)*phase_error + 1e-9
            cases += 1
print("Floating-point checks:", cases, "state/time/width triples and", 9*len(states),
      "initial difference quotients. No inference of convergence from samples.")
