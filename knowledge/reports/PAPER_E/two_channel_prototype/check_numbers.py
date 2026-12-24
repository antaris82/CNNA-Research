#!/usr/bin/env python3
"""Offline controls for the two-channel prototype. Run python3 check_numbers.py.

Standard library only. Integer and rational tests cover the 6,000 benchmark
blocks, the drift example, the seven-block enclosure, completion schedules,
pilot gains and rounded H19 bounds. H17 dates use the proved transfer law.
The lost-herald table is a floating-point cross-check through true gap 2,000.
The experimental inputs are transcriptions of Guerreiro et al., Table I.
No raw time tags are available here. These controls do not replay Lean.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import acos, ceil, cos, fsum, isqrt, pi, sqrt


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def rounded(x, target, label):
    """Check a strict half-unit error at the decimal scale printed in target."""
    places = len(target.partition(".")[2])
    check(abs(x - Q(target)) * (2 * 10**places) < 1, (label, target))


def root_bounds(n, scale=10**22):
    a = isqrt(n * scale**2)
    return Q(a, scale), Q(a + 1, scale)


SCALE = 1 << 64
ROOT = isqrt(7 * SCALE**2)
GRID = 1 << 52


def floor7(a, b, d):
    """Exact floor of (a+b sqrt(7))/d. A short enclosure usually suffices."""
    check(d > 0, "denominator")
    lo = a * SCALE + b * (ROOT + (b < 0))
    k = lo // (d * SCALE)
    # At most one threshold can be inside the enclosure for these arguments.
    check(abs(b) < d * SCALE, "enclosure too wide")
    if lo + abs(b) < (k + 1) * d * SCALE:
        return k
    delta = (k + 1) * d - a
    if b >= 0:
        above = delta <= 0 or 7 * b*b >= delta*delta
    else:
        above = delta < 0 and 7 * b*b <= delta*delta
    return k + int(above)


def registers():
    # (u + i sqrt(7) v)/d = exp(2ik phi). S/d sums the previous v/d.
    u, v, d, S = 1, 0, 1, 0
    prev = [0, 0]
    prev_drift = 0
    drift = Counter()
    trace = []
    waits = [0]
    for k in range(6000):
        n = k + 1
        mark = []
        for i, sign in enumerate((-1, 1)):
            early = floor7((337*k + 81)*d, sign*(337*S + 81*v), 674*d)
            last = floor7(n*d, sign*(S + v), 2*d)
            check(prev[i] <= early <= last <= prev[i]+1, ("contact", k, i))
            if last > prev[i]:
                first = early == last
                mark.append("AB"[i] + ("e" if first else "l"))
                # W at the crossing has the form (a+b sqrt(7))/den.
                if first:
                    a, b, den = (337*k+81)*d, sign*(337*S+81*v), 674*d
                else:
                    a, b, den = n*d, sign*(S+v), 2*d
                q = floor7((a-last*den)*GRID, b*GRID, den)
                check(0 <= q < GRID, "fractional part")
                waits.append(waiting_time(q))
            prev[i] = last
        check(len(mark) == int(k > 0), ("exclusive", k))
        trace.append("".join(mark))
        # Add n/6,000,000 to the cumulative weight of B only.
        new_drift = floor7((3_000_000 + 1)*n*d, 3_000_000*(S + v), 6_000_000*d)
        if k:
            drift[int(trace[-1][0] == "A") + new_drift - prev_drift] += 1
        prev_drift = new_drift
        u, v, d, S = u - 21*v, 3*u + v, 8*d, 8*(S + v)
    check(prev == [2999, 3000], "arm totals")
    head = "Bl Bl Ae Ae Bl Bl Ae Al Bl Bl Ae Al Al Be Be Al Al Be Be Al"
    check(" ".join(trace[1:21]) == head, "early/late trace")
    check(drift == {0: 4, 1: 5991, 2: 4}, "positive B drift")
    print("H6, blocks 1-20 (e early, l late):", head)
    print("H6, totals A/B:", *prev, "  B drift, 0/1/2 marks:", *(drift[j] for j in range(3)))
    for lag, short, full in [(0, 0, 0), (1, 474, 1391), (2, 939, 2749),
                             (100, 14, 42), (752, 1, 3)]:
        pairs = [x[0] == "B" and y[0] == "A"
                 for x, y in zip(trace[1:], trace[lag+1:])]
        check(sum(pairs[:2047]) == short, ("2047 anchors", lag))
        check(sum(pairs) == full, ("all anchors", lag))
        print(f"  lag {lag:3}: {short}/2047, {sum(pairs)}/{len(pairs)}")

    return trace, waits


def waiting_time(q):
    """Least silent ticks to completion for g=kappa=2, x in [q,q+1]/GRID.

    Round each lamp weight outwards. Its update is increasing, and exact
    completion requires a clipped control. Fail if an interval meets both
    sides of the clipping threshold.
    """
    check(100000*q >= GRID, "direct gain too small")
    if 2*q >= GRID:
        return 0
    check(2*(q+1) < GRID, "fresh ambiguity")
    lo = GRID - ((GRID-2*q)**2 + GRID-1)//GRID
    hi = GRID - (GRID-2*(q+1))**2//GRID
    denom = GRID**2
    for m in range(1, 8):
        if 2*lo >= GRID:
            return m
        check(2*hi < GRID, "renewal ambiguity")
        lo = GRID - ((GRID-lo)*(GRID-2*lo)**2 + denom-1)//denom
        hi = GRID - (GRID-hi)*(GRID-2*hi)**2//denom
    raise ArithmeticError("seven silent ticks insufficient")


def schedules(trace, waits, turns):
    # Once settled, the next excess is the fractional part of the cumulative
    # dose at a crossing. Between contacts H12 cannot start a second cell.
    check(max(waits) == 7, "largest pause")
    for arm, expected in [("A", 409), ("B", 407)]:
        check(sum(m == 0 and tag.startswith(arm) for tag, m in zip(trace, waits))
              == expected, ("immediate", arm))
    for permission, total, raw in [(False, 33568, 110), (True, 34384, 166)]:
        tick = 4  # block zero
        times = {"A": {}, "B": {}}
        starts = {}
        for k in range(1, 6000):
            arm, part = trace[k]
            starts[k] = tick
            times[arm][k] = tick + (3 if part == "e" else 4) + waits[k]
            tick += 4 + max(waits[k], int(permission))
            check(0 <= tick-times[arm][k] <= 1, "end offset")
        check(tick == total, "service length")
        A, B = times["A"], times["B"]
        uncorrected = len(set(A.values()) & {t+100 for t in B.values()})
        check(uncorrected == raw, "uncorrected pairs")
        print(f"H{13 if permission else 12}, ticks {tick}, raw pairs {uncorrected}")
        if not permission:
            for lag, expected in [(100, (555, 563, 12)), (752, (4209, 4212, 0))]:
                anchors = [j for j in B if j+lag in A]
                spans = [A[j+lag]-B[j] for j in anchors]
                gated = sum(B[j]-starts[j] == A[j+lag]-starts[j+lag] == 5
                            for j in anchors)
                check((min(spans), max(spans), gated) == expected, ("windows", lag))
                print(f"  lag {lag}, range {min(spans)}-{max(spans)}, gated {gated}")
    # H17. Use the proven transfer law and replay only the resulting dates.
    for m, pause, last, example in [(5, 7, 130526, 104), (1, 0, 26194, 30)]:
        dates = []
        for k in range(1, 6000):
            arm, part = trace[k]
            transfer = m*(turns[k]+1)
            line = 2 if part == "e" else 3+pause
            flight = 10 if arm == "A" else 110
            dates.append(transfer+line+flight+(waits[k] if pause else 0))
        check(max(dates) == last and dates[2] == example, ("H17 dates", m))
        print(f"H17, m={m}, rank 3 at {dates[2]}, last completion at {max(dates)}")


def table_and_planning():
    for name, na, ha, nb, hb, hab, target in [
        ("spacelike", 94800, 5570000, 63800, 5860000, 17145000, "0.001259"),
        ("timelike", 99000, 6130000, 62200, 6100000, 18345000, "0.001324"),
    ]:
        a, b, joint = Q(na, ha), Q(nb, hb), Q(4, hab)
        alpha = joint / (a*b)
        rounded(alpha, target, name)
        print(f"Table I, {name}: alpha={float(alpha):.9f}, implied p00={float(1-a-b+joint):.6f}")
    N, p, h = 17145000, Q("0.01703"), Q("0.56")
    other = Q(4, N)/(p * Q("0.01090"))
    rounded(other, "0.001257", "rounded marginals")
    independent = (N-1)*p**2
    alternative = independent * 2*(1-h)/(2-h)
    var = independent*(1-p**2) + 2*(N-2)*p**3*(1-p)
    z2 = (independent - alternative)**2/var
    rounded(independent, "4972", "independent")
    rounded(alternative, "3039", "alternating")
    check(Q("26.975")**2 < z2 < Q("26.985")**2, "independent sd units")
    print(f"Rounded marginals: alpha={float(other):.9f}")
    print(f"Planning only, h=.56: AA={float(alternative):.3f} vs "
          f"{float(independent):.3f}, difference={sqrt(z2):.4f} SD")


def seven_blocks():
    # H11, g=3/2. Weak T=1/4, starting from any residual at most 1.
    g = Q(3, 2)
    early, late = Q(81, 337), Q(256, 337)
    zmax = g*late/4
    check(zmax < Q(1, 2) and zmax*(2-zmax) < Q(3, 4), "weak bound")

    # Bright T=1. Each w(k-j) is a rational expression in t and sqrt(7).
    # All occurrences vary independently in this enclosure. On [a,b]<0
    # t and t^2 are monotone and 1+t^2 is positive. Corners suffice.
    bounds = (Q("-.0901"), Q("-.0899"))
    u, v = Q(1), Q(0)
    weights = []
    for _ in range(7):
        values = [(1 + (u*(1-x*x) + 2*y*v*s)/(1+z*z))/2
                  for x, y, z, s in product(bounds, bounds, bounds, root_bounds(7))]
        weights.append((min(values), max(values)))
        u, v = (u-21*v)/8, (3*u+v)/8

    def update(u):
        z = min(1, max(0, g*u))
        return u+(1-z)**2

    # Endpoints, clipping points, and the vertex of the middle quadratic.
    # Silences preserve residuals in [1/2,1].
    lo, hi = Q(1, 2), Q(1)
    scale = 10**18
    for j in range(6, -1, -1):
        for fraction in ((early, late) if j else (early,)):
            a = lo + fraction*weights[j][0] - 1
            b = hi + fraction*weights[j][1] - 1
            vals = [update(x) for x in (a, b, 0, Q(4, 9), Q(2, 3)) if a <= x <= b]
            lo = Q((min(vals)*scale)//1, scale)
            hi = Q(ceil(max(vals)*scale), scale)
            check(Q(1, 2) <= lo <= hi <= 1, ("residual", j))
    w = weights[0][0]
    test = g*(lo + late*w-1)
    check(lo >= Q(".928343734403") and w >= Q(".991947361400"), "bright enclosure")
    check(test > Q("1.02"), "bright full event")
    print("H11, bright r, w, gu lower bounds (truncated down):",
          *(f"{(x*10**12)//1}/10^12" for x in (lo, w, test)))


def pilot():
    # s_t = 7 u_t u_{t+1} / 2^(2t+3). Compare numerators at a common scale.
    tests = {
        100: (435, 212, "348.900988", 349),
        752: (3269, 751, "2419.587548", 2420),
        6000: (26081, 5050, "67998.600297", 67999),
    }
    u, v = 0, 1
    turns = []
    weak, numerator = 0, 0
    for t in range(26081):
        if u and v and (u > 0) == (v > 0):
            turns.append(t)
            p = 7*u*v
            if not numerator or p < numerator << (2*(t-weak)):
                weak, numerator = t, p
            if len(turns) in tests:
                n, index, target, gain = tests[len(turns)]
                required = Q(1 << (2*weak+3), numerator)
                check((t+1, weak, ceil(required)) == (n, index, gain), "pilot gain")
                rounded(required, target, "pilot threshold")
                print(f"H15, {len(turns)} packets in {n} turns, weakest at {weak}, "
                      f"gain >= {float(required):.9f} (rounded)")
        u, v = v, -3*v-4*u
    check(len(turns) == 6000, "total deliveries")
    for lag, gaps in [(1, {4, 5}), (100, {434, 435}), (752, {3268, 3269})]:
        hist = Counter(t-s for t, s in zip(turns[lag:], turns))
        check(set(hist) == gaps, ("pilot gaps", lag))
        print(f"  lag {lag}: {dict(sorted(hist.items()))}")
    return turns


def lost_heralds():
    # Floating-point cross-check. Integrate exactly shaped circular arcs
    # by splitting at their endpoints rather than sampling a phase grid.
    phi = acos(.75)
    p = phi/pi
    b = acos((2*sqrt(7)-3)/4)/pi
    # In turns the even B set is H_0 union L_1. The odd B set is
    # the complement of L_0 union H_1. Move the second test back by m*p.
    arcs = [((0., p/2), (.5-p, b/2)), ((.5, b/2), (-p, p/2))]

    def B(x, parity):
        inside = any(abs((x-c+.5) % 1 - .5) < r for c, r in arcs[parity])
        return inside != bool(parity)

    def ratio(m):
        delta = (m*p) % 1
        length = 0.
        for i in (0, 1):
            j = (i+m) % 2
            cuts = [0., 1.]
            for group, shift in [(i, 0.), (j, delta)]:
                for c, r in arcs[group]:
                    cuts.extend(((c-r-shift) % 1, (c+r-shift) % 1))
            cuts.sort()
            for left, right in zip(cuts, cuts[1:]):
                x = (left+right)/2
                if B(x, i) and not B(x+delta, j):
                    length += right-left
        return 2*length  # average two parities and divide by (1/2)^2

    values = [(ratio(m), 1-cos(2*m*phi)/2) for m in range(2001)]
    check(abs(values[1][0] - 2*(1-p-b)) < 1e-12, "first lag")
    check(abs(values[2][0] - 2*(7*p+b-1)) < 1e-12, "second lag")

    def kept(h, lag):
        weight = h**lag
        terms = []
        for m in range(lag, len(values)):
            terms.append((weight, weight*values[m][0], weight*values[m][1]))
            weight *= (1-h)*m/(m+1-lag)
        mass, h6, ind = map(fsum, zip(*terms))
        check(abs(mass-1) < 1e-12, ("numerical weight sum", h, lag))
        return h6, ind

    print("Lost heralds (numerical), H6 at 100/752 and independent at 100/752")
    for h, row in [(1.,     "0.029406 0.001592 0.500282 0.500000"),
                   (0.9999, "0.038449 0.071064 0.504825 0.533191"),
                   (0.999,  "0.119674 0.618122 0.545970 0.810225"),
                   (0.99,   "0.776840 1.002438 0.893213 0.999759"),
                   (0.56,   "0.999837 1.000000 1.000000 1.000000")]:
        a, b100 = kept(h, 100)
        c, b752 = kept(h, 752)
        computed = " ".join(f"{z:.6f}" for z in (a, c, b100, b752))
        check(computed == row, (h, computed))
        print(f"  h={h:.4f}  {computed}")


def h19():
    # Minimum dark response for response at least y on a state of
    # ready overlap sqrt(1-x): (sqrt((1-x)y) - sqrt(x(1-y)))^2.
    for x, target in [(Q(7, 16), "0.160758"), (Q(3, 4), "0.150408")]:
        y = 1-(1-x)**3
        a, b = (1-x)*y, x*(1-y)
        check(a > b, "positive root")
        p = a*b
        roots = root_bounds(p.numerator*p.denominator)
        interval = [a + b - 2*s/p.denominator for s in reversed(roots)]
        for endpoint in interval:
            rounded(endpoint, target, "H19")
        print(f"H19, x={x}, y={y}, minimum ready weight {float(interval[0]):.9f}")


if __name__ == "__main__":
    # Near a threshold on either side, also covering the exact fallback.
    check(floor7(-ROOT, SCALE, 2) == 0 and floor7(ROOT, -SCALE, 2) == -1, "threshold")
    check(floor7(4, 0, 2) == 2, "exact tie")
    trace, waits = registers()
    table_and_planning()
    lost_heralds()
    seven_blocks()
    schedules(trace, waits, pilot())
    h19()
    print("PASS")
