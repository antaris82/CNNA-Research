"""Successive arities. Exact checks of the scalar recurrence against Gram updates."""

from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")


def rate(p):
    return F(p - 1, p)


def overlap(p):
    return F(p - 1, p**3)


def gram(i, j):
    if i == 0:
        if j == 0:
            return 1
        return rate(abs(j)) * (1 if j > 0 else overlap(-j))
    if j == 0:
        return gram(j, i)
    p, q = abs(i), abs(j)
    if p == q:
        if i != j:
            return 0
        return 1 if i > 0 else overlap(p) * (1 - overlap(p))
    if p > q:
        return gram(j, i)
    if j < 0:
        return 0
    return rate(p) / rate(q) * (1 if i > 0 else overlap(p))


def read(i, z):
    return sum(gram(i, j) * x for j, x in z.items())


def run(start, steps, count):
    # Positive keys w_p, negative keys h_p y_p, key zero the fixed edge e.
    z = {0: F(1)}
    leak = F(0)
    for p in range(start, start + steps):
        a, l = rate(p), overlap(p)
        g = l * (1 - l)
        m = count(p)
        x, y = read(p, z), read(-p, z) / g
        assert x == a - leak / a and y == l * a / g
        w, b = x, y
        for _ in range(2 * m):
            w, b = (2 * l - 1) * w - 2 * g * b, 2 * w + (2 * l - 1) * b
        z[p], z[-p] = w - x, b - y
        assert w*w + g*b*b == x*x + g*y*y

        # c = cos(m theta), v = sin(m theta)/h.
        c, v = 1, 0
        d, f = 1 - 8*g, 4*(1 - 2*l)
        for _ in range(m):
            c, v = c*d - g*v*f, v*d + c*f
        nxt = (c - l*v)*leak + (1 - c)*a*a/(1 - l)
        if m == 1:
            assert nxt == (1 - 12*l + 16*l*l)*leak + 8*l*a*a
        assert nxt == 1 - read(0, z)
        leak = nxt
    assert sum(x * read(i, z) for i, x in z.items()) == 1


runs = 0
for start in (2, 3, 10, 25, 100):
    for count in (lambda p: 1, isqrt, lambda p: (p + 1) % 4):
        run(start, 12, count)
        runs += 1
print(f"PASS {runs} exact Gram products, {runs*12} successive updates. No asymptotic test.")
