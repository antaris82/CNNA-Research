#!/usr/bin/env python3
"""Check all oriented chord certificates directly in the integer ring Z[i sqrt(7)]."""
from fractions import Fraction


def mul(x, y):
    a, b = x
    c, d = y
    return a*c - 7*b*d, a*d + b*c


def power(k):
    z = (1, 0)
    w = (-31, 3 if k > 0 else -3)
    for bit in bin(abs(k))[2:]:
        z = mul(z, z)
        if bit == '1':
            z = mul(z, w)
    return z


def verify(g, q, r):
    # Z=(-31+3i sqrt(7))/32 and 31**2+7*3**2=32**2.
    for k in (q, -r):
        x, y = power(k)
        den = 1 << (5*abs(k))
        # Chord^2=2(1-Re Z^k) < 7/(64g^2).
        if y <= 0 or not 0 < 128*(den-x)*g.numerator**2 < 7*den*g.denominator**2:
            raise ArithmeticError((g, k))
    print(g, q, r, 'pass', flush=True)


if __name__ == '__main__':
    P = Fraction(3033, 1024)
    for g, q, r in [(2, 37, 13), (50, 376, 3171), (200, 376, 4675),
                    (280*P, 5051, 50134), (1995*P, 497417, 70338),
                    (20000*P, 1130459, 70338)]:
        verify(Fraction(g), q, r)

        a = 1/(2*Fraction(g))
        e = a/16
        B = 2*(q+r)
        eps = e/(2*B)
        h = 2//e + 1
        if not (4*e <= a/4 and 3*a/4+e < a and 2*B*eps <= e and h*e > 2):
            raise ArithmeticError('insufficient slack')
        print('  strict-gap length', B*h, 'gap', eps, flush=True)
