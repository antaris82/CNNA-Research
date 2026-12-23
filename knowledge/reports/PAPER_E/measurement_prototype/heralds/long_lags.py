"""Exploratory even-lag checks for Paper E. See LongLags.md. Python 3.9+."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from check_lags import D, coded_trace, direct_port, interval, phase_bounds


def distance(k, p):
    """Enclose dist(k*p, Z) in units of 1/(2D)."""
    a, b = 2*k*p[0], 2*k*p[1]
    near = ((a+D)//(2*D))*(2*D)
    assert near-D < a <= b < near+D
    assert a > near or b < near
    return tuple(sorted((abs(a-near), abs(b-near))))


def first_even(p, target):
    for k in range(2, 753, 2):
        delta = distance(k, p)
        if delta[1] < target[0]:
            return k
        assert target[1] < delta[0]
    raise ArithmeticError("no qualifying lag")


def independent(k):
    """Normalized limiting rate for independent trials with rotating weights."""
    c, s, den = 1, 0, 1
    for _ in range(k):
        c, s, den = c-21*s, 3*c+s, 8*den
    assert c*c+7*s*s == den*den
    return interval(2*den-c, 2*den-c, 2*den, 12)


def pairs(A, k, n):
    assert n+k <= len(A)
    return sum((1-A[i])*A[i+k] for i in range(n))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    p, b = phase_bounds()
    lo, hi = p
    # In 1/(2D) units, the two gaps are 1-3p-b and 1+p-b in units of D.
    short = D-3*hi-b[1], D-3*lo-b[0]
    long_min = D+lo-b[1]
    assert 0 < short[0] <= short[1] < long_min
    lags = first_even(p, (D//50, D//50)), first_even(p, short)
    assert lags == (100, 752)
    print("short gap in turns", interval(*short, 2*D, 12))

    # Blocks 1..5999, with direct port cross-check through 2047+752.
    A = coded_trace(6000, p, b)[2]
    raw = direct_port(2047+max(lags))[1:]
    assert raw == A[:len(raw)]
    for k, small, full in ((1, 474, 1391), (2, 939, 2749),
                           (100, 14, 42), (752, 1, 3)):
        print(f"lag {k}  independent varying {independent(k)}  fixed iid 1")
        if k in lags:
            d = distance(k, p)
            assert d[1] < min(2*lo, 2*b[0], long_min)
            assert (d[1] < short[0]) if k == 752 else (short[1] < d[0])
            r = [4*(x+min(x,y)) for x,y in zip(d,short)]
            print("  shift in turns", interval(*d, 2*D, 12))
            print("  H6 normalized limit", interval(*r, 2*D, 12))
        n = len(A)-k
        assert pairs(raw, k, 2047) == small
        assert pairs(A, k, n) == full
        print(f"  B to A counts {small}/2047 and {full}/{n}")


if __name__ == "__main__":
    main()
