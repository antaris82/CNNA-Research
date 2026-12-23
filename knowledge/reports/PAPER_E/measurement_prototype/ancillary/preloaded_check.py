"""Finite interval check of the H11 scalar recurrence in units P = 1.

The transfer is evaluated at every tick, including the two zero doses.
All intervals have denominator D and are rounded outwards.
This cross-check takes the source weight formula as input.
"""
from fractions import Fraction
from math import isqrt

N = 128
D = 1 << 1800
SQ = isqrt(7 * D * D)
GAIN = 2


def up(x, d):
    return -((-x) // d)


def lamp(x):
    y = min(D, max(0, GAIN * x))
    return y * (2 * D - y)


def dose(u, v, d, arm, share, T):
    # cos(2k phi) + i sin(2k phi) = (u + i v sqrt(7))/d.
    assert u * u + 7 * v * v == d * d
    low, high = sorted((arm * v * SQ, arm * v * (SQ + 1)))
    a = share * T.numerator
    b = 337 * T.denominator * 2 * d
    return (D * d + low) * a // b, up((D * d + high) * a, b)


def run(arm, T, old):
    m0 = int(D * old)
    ml = mh = m0
    yl = yh = 0
    u, v, d = 1, 0, 1
    late = []
    peak = 0
    for _ in range(N):
        for share in (0, 0, 81, 256):
            al, ah = dose(u, v, d, arm, share, T)
            yl, yh = yl + al, yh + ah
            lower = lamp(yl - mh - D) // D
            upper = up(lamp(yh - ml - D), D)
            assert lower <= upper
            ml, mh = ml + lower, mh + upper
            assert upper < D or lower == D
            peak = max(peak, upper)
            if T <= 1:
                assert yl - mh >= -m0 and yh - ml <= D
                assert 4 * upper <= 3 * D
        late.append(lower == D)
        u, v, d = u - 21 * v, 3 * u + v, 8 * d
    assert mh - ml < D >> 40
    if T > 8:
        assert all(late[8:])
    # Print integer enclosures in units of 10^-6, plus final-contact totals.
    return ((ml - m0) * 10**6 // D, up((mh - m0) * 10**6, D),
            up(peak * 10**6, D), sum(late))


if __name__ == "__main__":
    print("T old arm new_low new_high peak_high final_full")
    for intensity in (Fraction(1, 4), Fraction(16)):
        for mass in (Fraction(0), Fraction(7, 4), Fraction(13)):
            for sign in (-1, 1):
                print(intensity, mass, sign, *run(sign, intensity, mass))
