#!/usr/bin/env python3
"""Certify short oriented chords in the proof of Recurrence.md by integer arithmetic."""
from fractions import Fraction
from math import ceil, isqrt

D = 1 << 256
# Each interval [l,h] represents [l/D,h/D].
unit = ((D, D), (0, 0))
s = isqrt(7*D*D)
rotor = ((-31*D//32, -31*D//32), (3*s//32, -(-(3*(s+1))//32)))


def mul(a, b):
    corners = [x*y for x in a for y in b]
    return min(corners)//D, -((-max(corners))//D)


def product(z, w):
    a, b = z
    c, d = w
    x, y = mul(a, c), mul(b, d)
    u, v = mul(a, d), mul(b, c)
    return (x[0]-y[1], x[1]-y[0]), (u[0]+v[0], u[1]+v[1])


def power(k):
    z, w = unit, rotor
    while k:
        if k & 1:
            z = product(z, w)
        w = product(w, w)
        k >>= 1
    return z


def certify(g, q, r):
    a = Fraction(1)/(2*g)
    for k in (q, -r):
        x, y = power(abs(k))
        if not (y[0] > 0 if k > 0 else y[1] < 0):
            raise ArithmeticError('orientation')
        # |z^k - 1|^2 = 2(1-Re(z^k)), since the exact z is unitary.
        if not 32*(D-x[0]) < 7*a*a*D:
            raise ArithmeticError('angular gap')
    B = 2*(q+r)
    H = ceil(4/a)
    print(g, q, r, B, H, B*H)


if __name__ == '__main__':
    P = Fraction(3033, 1024)
    print('g q r B H BH')
    for num, q, r in [(2, 37, 13), (50, 376, 3171), (200, 376, 4675),
                      (280*P, 5051, 50134), (1995*P, 497417, 70338),
                      (20000*P, 1130459, 70338)]:
        certify(Fraction(num), q, r)
