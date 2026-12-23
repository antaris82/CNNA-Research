#!/usr/bin/env python3
"""Paper E, Theorem 8. Standard library only, no float used for certificates.

Run with Python 3.9+ and assertions enabled. All phase comparisons needed
for the finite checks must be decided by outward-rounded integer bounds.
See CHECKS.md for the index convention and the discrepancy argument.
"""
import argparse
from math import isqrt

Q = 10**62                      # internal denominator for radians
D = 10**36                      # denominator for lengths in turns


def ceildiv(a, b):
    return -((-a) // b)


def sqrt_bounds(a, b):
    """Enclose sqrt(a/b) at denominator Q."""
    q = isqrt((a * Q**2) // b)
    return q, q + 1


def atan_point(z):
    """Enclose Q atan(z/Q) by 200 terms and a one-sided remainder."""
    assert 0 < 5*z < 3*Q
    lo = hi = 0
    p = r = z
    for j in range(200):
        # p/Q <= (z/Q)^(2j+1) <= r/Q.
        left, right = p // (2*j+1), ceildiv(r, 2*j+1)
        if j % 2:
            lo, hi = lo - right, hi - left
        else:
            lo, hi = lo + left, hi + right
        p = p*z*z // Q**2
        r = ceildiv(r*z*z, Q**2)
    return lo, hi + ceildiv(r, 401)


def atan_bounds(lo, hi):
    return atan_point(lo)[0], atan_point(hi)[1]


def phase_bounds():
    a, b = atan_bounds(Q//5, Q//5)
    c, d = atan_bounds(Q//239, ceildiv(Q, 239))
    pl, ph = 16*a - 4*d, 16*b - 4*c                 # Machin's identity
    r, t = sqrt_bounds(7, 1)
    u, v = sqrt_bounds(1, 7)
    j = sqrt_bounds(7*Q-2*t, Q+2*t)[0]
    k = sqrt_bounds(7*Q-2*r, Q+2*r)[1]

    def turns(lo, hi):
        al, ah = atan_bounds(lo, hi)
        return 2*al*D // ph, ceildiv(2*ah*D, pl)

    return turns(u, v), turns(j, k)


def decimal(n, digits):
    return f"{n//10**digits}.{n%10**digits:0{digits}d}"


def interval(lo, hi, den, digits=24):
    fac = 10**digits
    return (f"[{decimal(lo*fac//den, digits)}, "
            f"{decimal(ceildiv(hi*fac, den), digits)}]")


def sign(a, b):
    """Sign of a + b sqrt(7) for integers. Square only opposite signs."""
    if b < 0:
        return -sign(-a, -b)
    if a >= 0:
        return int(a > 0 or b > 0)
    return (7*b*b > a*a) - (7*b*b < a*a)


def direct_port(last):
    """Rotate the two amplitudes in Q(sqrt(7)) and integrate each packet.

    Return A's mark bit for blocks 0..last (block zero is silent).
    At step k the port denominator is 4^k, the balance denominator 2*16^k.
    """
    a, b, c, d = 1, 0, -1, 0
    balances = [(0, 0), (0, 0)]
    den = 2
    trace = bytearray()
    for k in range(last + 1):
        assert a*a + 7*b*b + c*c + 7*d*d == den and a*b + c*d == 0
        hits = []
        for i, (p, q) in enumerate(((a, b), (c, d))):
            h, j = balances[i]
            w, v = p*p + 7*q*q, 2*p*q
            h, j = h+w, j+v
            hit = sign(h-den, j)
            assert hit != 0
            mark = int(hit > 0)
            hits.append(mark)
            h -= mark*den
            assert sign(h, j) >= 0 and sign(h-den, j) < 0
            balances[i] = (16*h, 16*j)
        assert sum(hits) == int(k > 0)
        trace.append(hits[0])
        a, b, c, d = -3*a - 7*d, -3*b - c, 7*b - 3*c, a - 3*d
        den *= 16
    return trace


def events(A, n):
    """A is indexed from block 1. Each event starts at the same B index."""
    return tuple(bytearray((1-A[i])*A[i+lag] for i in range(n))
                 for lag in (1, 2))


def coded_trace(n, X, Y):
    """H_i and L_i at native pulse i, followed by A at block i+1."""
    xl, xh = X
    yl, yh = Y
    H, L = bytearray(), bytearray()
    prev = 0
    for i in range(n):
        curr = (i+1)*xl // D
        assert curr == (i+1)*xh // D
        H.append(curr-prev)
        prev = curr
        # L_i iff distance of (i+1/2)x to a half-integer is < y/2.
        low = (2*i+1)*xl
        high = (2*i+1)*xh
        center = (2*(low//(2*D))+1)*D
        assert high < center+D
        if center-yl < low and high < center+yl:
            L.append(1)
        else:
            assert high < center-yh or low > center+yh
            L.append(0)
    A = bytearray()
    for i in range(n-1):
        z = H[i]+L[i+1] if i % 2 else L[i]+H[i+1]
        assert z <= 1
        A.append(1-z if i % 2 else z)
    return H, L, A


def test_identities(N, H, L, E, F):
    """Test both pointwise identities against the coded marks."""
    for i in range(0, 2*N, 2):
        assert E[i]+E[i+1] == 1-L[i]-H[i+1]
        assert F[i+1]+F[i+4] == sum(H[i+1:i+8])+L[i+2]+L[i+6]-L[i+4]-1


def saw_bounds(N, X, Z):
    """One-sided counts for any translate of an arc of length z.

    Search positive m, using d={2mx} below and above z. For each side
    minimize N |z-d| + m with directed bounds on the gap. Return integer
    enclosures for counts and the chosen offsets. Larger m cannot improve
    a side once m exceeds its certified error.
    """
    xl, xh = X
    zl, zh = Z
    low = high = N*D
    left, right = 0, N
    ml = mh = 0
    m = 1
    while m*D < max(low, high):
        q, dl = divmod(2*m*xl, D)
        dh = 2*m*xh - q*D
        if dh < zl:
            cost = N*(zh-dl)+m*D
            if cost < low:
                low, ml = cost, m
                left = max(0, (N*dl)//D - m + 1)
        elif zh < dl and dh < D:
            cost = N*(dh-zl)+m*D
            if cost < high:
                high, mh = cost, m
                right = min(N, ceildiv(N*dh, D) + m - 1)
        m += 1
    return left, right, ml, mh


def prefix(M, X, Y, H, L, E, F):
    N, extra = divmod(M, 2)
    k = 2*N
    hmin, hmax, hm, hp = saw_bounds(N, X, X)
    lmin, lmax, lm, lp = saw_bounds(N, X, Y)
    assert hmin <= sum(H[1:k:2]) <= hmax
    assert lmin <= sum(L[:k:2]) <= lmax
    base = k*X[0]//D
    assert base == k*X[1]//D
    # Sum_{j=1..7} H_j(N) = 3 floor(2Nx) + H_1(N) + h_edge.
    h_edge = sum(H[k+i]-H[i] for j in range(1, 8) for i in range(j % 2, j, 2))
    l_edge = L[k]-L[0]+L[k+4]-L[4]
    f_edge = F[0]+F[2]-F[k]-F[k+2]
    total = 3*base + h_edge + l_edge + f_edge
    e1, e2 = sum(E[:M]), sum(F[:M])
    assert e1 == N-sum(L[:k:2])-sum(H[1:k:2])+extra*E[k]
    assert e1+e2 == total + extra*(E[k]+F[k])
    low, high = N-hmax-lmax, N-hmin-lmin
    b1 = max(0, low)+extra*E[k], min(k, high)+extra*E[k]
    b2 = max(0, total-high)+extra*F[k], min(k, total-low)+extra*F[k]
    assert b1[0] <= e1 <= b1[1] and b2[0] <= e2 <= b2[1]
    print(f"M={M}  counts=(0, {e1}, {e2})")
    print(f"  saw offsets below/above: H=({hm},{hp}), L=({lm},{lp})")
    print(f"  finite count bounds: lag 1 {b1}, lag 2 {b2}")
    for lag, value in ((1, e1), (2, e2)):
        print(f"  lag {lag} frequency {interval(value, value, M, 12)}")
    return e1, e2


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", type=int, default=4_000_000,
                        help="additional positive anchor count (default 4000000)")
    M = parser.parse_args().large
    if M < 1:
        parser.error("--large must be positive")
    X, Y = phase_bounds()
    xl, xh = X
    yl, yh = Y
    assert D//5 < xl < xh < yl < yh < D-3*xh and 4*xh < D
    print("x =", interval(xl, xh, D))
    print("y =", interval(yl, yh, D))
    print("C1 =", interval(D-xh-yh, D-xl-yl, 2*D))
    print("C2 =", interval(7*xl+yl-D, 7*xh+yh-D, 2*D))
    raw = direct_port(2049)
    first, second = events(raw[1:], 2047)
    assert (sum(first), sum(second)) == (474, 939)
    print("Exact port recurrence, 2047 anchors: (0, 474, 939)")
    last = max(2047, M)
    H, L, A = coded_trace(last+9, X, Y)
    assert A[:2049] == raw[1:]
    E, F = events(A, last+5)
    test_identities(last//2, H, L, E, F)
    assert prefix(2047, X, Y, H, L, E, F) == (474, 939)
    prefix(M, X, Y, H, L, E, F)


if __name__ == "__main__":
    main()
