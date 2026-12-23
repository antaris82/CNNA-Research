"""Exact check independent of check_lags.py. Run with Python 3 and asserts enabled."""
from math import acos, pi, sqrt


def sgn(a, b):
    """Sign of a + b sqrt(7) for integral a, b."""
    if b == 0:
        return (a > 0) - (a < 0)
    if a == 0 or a * b > 0:
        return 1 if b > 0 else -1
    d = a * a - 7 * b * b
    assert d != 0
    return (1 if a > 0 else -1) * (1 if d > 0 else -1)


def experiment(m):
    # cos(2 k phi) + i sin(2 k phi) = (u + i v sqrt(7))/den
    u, v, den = 1, 0, 1
    # Residual i = (p_i + q_i sqrt(7))/(2 den) before the block.
    r = [(0, 0), (0, 0)]
    a, b, early = [], [], []
    for k in range(m + 3):
        assert u*u + 7*v*v == den*den
        flags = []
        for i, t in enumerate([-1, 1]):
            p, q = r[i]
            assert sgn(p, q) >= 0 and sgn(p - 2*den, q) < 0
            e = sgn(337*(p-2*den) + 81*den, 337*q + 81*t*v)
            f = sgn(p-den, q+t*v)
            assert e != 0 and f != 0
            if e > 0:
                early.append(k)
                assert f > 0
            flags.append(int(f > 0))
            r[i] = 8*(p + den*(1-2*flags[i])), 8*(q+t*v)
        assert sum(flags) == int(k > 0)
        a.append(flags[0])
        b.append(flags[1])
        u, v, den = u-21*v, 3*u+v, 8*den
    assert [k for k in early if k <= 20] == [3, 4, 7, 11, 14, 15, 18, 19]
    assert [k for k in range(1,21) if a[k]] == [3,4,7,8,11,12,13,16,17,20]
    return [sum(b[k]*a[k+l] for k in range(1,m+1)) for l in range(3)]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    counts = experiment(2047)
    assert counts == [0,474,939]
    print('Exact ordered B(k)A(k+l) counts for 2047 anchors', counts)
    p, b = acos(3/4)/pi, acos((2*sqrt(7)-3)/4)/pi
    print('Floating point check of C1 and C2', (1-p-b)/2, (7*p+b-1)/2)
