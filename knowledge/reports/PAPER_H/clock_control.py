"""Finite exact checks for the R249 rational coordinate model, not a proof of its limit."""
from fractions import Fraction as F
from math import isqrt


if not __debug__:
    raise RuntimeError("Enable assertions")


def mul(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))


def transpose(a):
    return tuple(zip(*a))


def reflection(a):
    return tuple(tuple(2 * a[i][j] - int(i == j) for j in range(2))
                 for i in range(2))


def count(t, g):
    return isqrt((t * t) // (16 * g))


def check(q):
    l = F(q - 1, q**3)
    g = l * (1 - l)
    gram = ((1, 0), (0, g))
    base = ((1, 0), (0, 0))
    deep = ((l, -g), (-1, 1-l))
    for p in (base, deep):
        assert mul(p, p) == p
        assert mul(gram, p) == mul(transpose(p), gram)
    r = mul(reflection(base), reflection(deep))
    assert r == ((2*l-1, -2*g), (2, 2*l-1))
    assert mul(mul(transpose(r), gram), r) == gram
    step = mul(r, r)
    assert (step[0][0]-1)**2 + g*step[1][0]**2 == 16*g
    assert mul(mul(transpose(step), gram), step) == gram
    for t in (F(0), F(1, 13), F(1), F(11, 3), F(100)):
        m = count(t, g)
        assert 16*m**2*g <= t**2 < 16*(m+1)**2*g
        k = count(4*t, g)
        assert k**2*g <= t**2 < (k+1)**2*g


if __name__ == '__main__':
    for q in range(2, 258):
        check(q)
    print("PASS: 256 arities, rational projection, Gram, step and chord identities, 1280 count and preparation brackets")
