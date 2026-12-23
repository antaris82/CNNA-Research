#!/usr/bin/env python3
"""Independent exact check of the binary branch of Paper E's active gate.

Python 3 standard library. Run with assertions enabled. No Lean data imported.
Block indices start at zero. The price P is 3033/1024 in writer units.
The input weights are derived from the intensity recurrence of the free
rotor, with q0 = (1,-1), not from an assumed mark sequence. This tests the
two scalar control comparisons. It does not simulate the full Omega state.
"""
from collections import Counter


def sign(a, b):
    """Sign of a + b sqrt(7) for two integers."""
    if a * b >= 0:
        return (a + b > 0) - (a + b < 0)
    delta = a * a - 7 * b * b
    return (1 if a > 0 else -1) * ((delta > 0) - (delta < 0))


def inputs(n, static=False):
    """Integer triples (a,b,D) for Y/P = (a+b sqrt(7))/D at both contacts.

    On A, w_k = 1/2 + z_k sqrt(7)/d_k with z0=0, z1=-12, d_k=16*4^k.
    The centered weights obey h[k+2] = h[k+1]/4 - h[k]. Arm B has -z.
    The early pulse deposits 81/337 of the block weight.
    """
    z, nxt, d, prefix = 0, (0 if static else -12), 16, 0
    for k in range(n):
        assert sign(d // 2, z) > 0 and sign(d // 2, -z) > 0
        for stage, share in (("early", 81), ("late", 337)):
            a = (337 * k + share) * (d // 2)
            b = 337 * prefix + share * z
            for arm, coeff in (("A", b), ("B", -b)):
                yield (k, stage, arm), a, coeff, 337 * d
        prefix, d = (prefix + z) * 4, d * 4
        z, nxt = nxt, nxt - 16 * z


def restrict(best, a, b, d, point):
    """Minimum of strictly positive residuals with nested denominators."""
    if best:
        x, y, base, _ = best
        ratio, rem = divmod(d, base)
        assert not rem
        if sign(a - ratio*x, b - ratio*y) >= 0:
            return best
    return a, b, d, point


def enough(kappa, a, b, d):
    return sign(3033*kappa*a - 1024*d, 3033*kappa*b) >= 0


def least_integer(best):
    a, b, d, point = best
    lo, hi = 0, 1
    while not enough(hi, a, b, d):
        lo, hi = hi, hi * 2
    while hi - lo > 1:
        m = (lo + hi) // 2
        if enough(m, a, b, d):
            hi = m
        else:
            lo = m
    assert enough(hi, a, b, d) and not enough(hi-1, a, b, d)
    return hi, point


def replay(n, kappa=None, static=False):
    """kappa=None requests the exact binary specification for comparison.

    For a finite gain, stop immediately if 0 < kappa*x < 1. No integer
    tape update is justified beyond the first unsaturated response.
    """
    mass = Counter()
    seen, equality = [], []
    fire_min = all_min = None
    for point, a, b, d in inputs(n, static):
        _, _, arm = point
        a -= d * (mass[arm]+1)
        s = sign(a, b)
        if s == 0:
            equality.append(point)
            assert static
        if s > 0:
            if kappa is not None and not enough(kappa, a, b, d):
                return seen, equality, point, None, None
            mass[arm] += 1
            seen.append(point)
            fire_min = restrict(fire_min, a, b, d, point)
        else:
            a += d
        assert sign(a, b) > 0 and sign(a-d, b) <= 0
        all_min = restrict(all_min, a, b, d, point)
    return seen, equality, None, least_integer(fire_min), least_integer(all_min)


def check(n):
    hits, ties, partial, fire, spaced = replay(n)
    assert not ties and partial is None
    assert [k for k, _, _ in hits] == list(range(1, n))
    k, _ = fire
    assert k <= spaced[0]
    assert replay(n, k) == (hits, [], None, fire, spaced)
    prefix, _, failed, _, _ = replay(n, k-1)
    assert failed is not None and hits[:len(prefix)+1] == prefix+[failed]
    print(f"blocks 0..{n-1}, minimum K for saturated fires {fire}, "
          f"minimum K for all post-contact margins (Spaced) {spaced}")
    print(f"K={k}: {len(hits)} fires, 0 partial, by arm and contact "
          f"{dict(Counter((a, e) for _,e,a in hits))}")
    print(f"K={k-1}: {len(prefix)} fires before first partial {failed}")
    if n == 2073:
        A = {i for i,_,a in hits if a == "A"}
        B = {i for i,_,a in hits if a == "B" and 1 <= i <= 2047}
        lag = [sum(i+l in A for i in B) for l in (0,1,2,25)]
        assert lag == [0,474,939,506]
        print("2047 anchor blocks, lags 0/1/2/25:", lag)
    stamps = {(a, 4*i + (3 if e == 'early' else 4)) for i,e,a in hits}
    for delayA, delayB in ((60,60), (10,110)):
        A = {t + delayA for a,t in stamps if a == 'A'}
        B = {t + delayB for a,t in stamps if a == 'B'}
        assert not ({t-delayA for t in A} & {t-delayB for t in B})
        if n == 2073:
            assert len(A&B) == (0 if delayA == delayB else 193)
        print(f"delays {delayA}/{delayB}: {len(A&B)} same raw tick, 0 corrected")


def static_control():
    hits, ties, partial, _, _ = replay(8, 4, static=True)
    assert partial is None
    assert ties == [(k, "late", a) for k in (1,3,5,7) for a in "AB"]
    assert hits == [(k, "early", a) for k in (2,4,6) for a in "AB"]
    print("static 50:50, K=4: both dark on ties at late 1,3,5,7; "
          "both fire at early 2,4,6")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions (no -O).")
    for blocks in (256, 2049, 2073):
        check(blocks)
    static_control()
