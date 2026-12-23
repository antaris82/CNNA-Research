#!/usr/bin/env python3
"""Exact finite check of Pilot12Run.law and the gain in Pilot12Gain.
Use --indices to print every positive raw slot. No clock calibration or
physical identification of a positive slot with a herald is assumed.
"""
import argparse
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without -O so that all checks execute.")

# k: (minimum raw length, index of weakest positive, ceil(gain), #gaps4, #gaps5)
EXPECTED = {100: (435, 212, 349, 65, 34),
            752: (3269, 751, 2420, 491, 260),
            6000: (26081, 5050, 67999, 3919, 2080)}


def positives(length):
    # z_0 = 1, z_1 = (-3 + i sqrt(7))/4. By the characteristic polynomial
    # Im(z_t) = sqrt(7) u_t / 2^(t+1), u_(t+2) = -3 u_(t+1) - 4 u_t.
    u, v = 0, 1
    for t in range(length):
        if (u > 0 and v > 0) or (u < 0 and v < 0):
            yield t, 7*u*v, 2*t+3  # positive s_t = numerator / 2^exponent
        u, v = v, -3*v-4*u


def bounds(num, den, digits=12):
    """Outward decimal enclosure obtained by integer division only."""
    scale = 10**digits
    lo, rem = divmod(num*scale, den)
    hi = lo + int(rem != 0)
    assert lo*den <= num*scale <= hi*den

    def dec(n):
        return f"{n//scale}.{n%scale:0{digits}d}"
    return f"[{dec(lo)}, {dec(hi)}]"


def main(show):
    # Direct signed complex multiplication for the first 80 slots.
    # z_t = (x + i sqrt(7) y) / 4^t.
    x, y = 1, 0
    direct = {}
    for t in range(80):
        x, yy = -3*x-7*y, x-3*y
        if y*yy > 0:
            direct[t] = 7*y*yy
        y = yy
    assert {t: a << (4*t+2-b) for t, a, b in positives(80)} == direct
    indices, gaps = [], Counter()
    weakest, num, exp = -1, 1, 0
    frozen, miss = None, None
    length = 30001
    for t, a, b in positives(length):
        if indices:
            gaps[t-indices[-1]] += 1
        indices.append(t)
        k = len(indices)
        # Compare dyadic stimuli exactly. Keep the first minimizer.
        if weakest < 0 or a < (num << (b-exp)):
            weakest, num, exp = t, a, b
        if k in EXPECTED:
            power = 1 << exp
            gain = (power+num-1)//num
            assert (gain-1)*num < power <= gain*num
            assert (t+1, weakest, gain, gaps[4], gaps[5]) == EXPECTED[k]
            print(f"k={k} n={t+1} frequency={bounds(k,t+1)} "
                  f"gaps4={gaps[4]} gaps5={gaps[5]}")
            print(f"  max(1/s_t) at t={weakest} in {bounds(power,num)} "
                  f"least integer gain={gain} min positive s={bounds(num,power)}")
            if k == 100:
                frozen = gain
        if frozen and miss is None and frozen*a < (1 << b):
            miss = t, k
            print(f"Frozen K={frozen}: first unsaturated positive at t={t}, "
                  f"ordinal={k}, K*s_t={bounds(frozen*a,1 << b)}")
    assert miss == (539, 124)
    assert indices[:3] == [4, 8, 13] and len(indices) == 6901
    assert gaps == {4: 4507, 5: 2393} and weakest == 5050
    print(f"PASS raw slots=[0,{length}) positives={len(indices)} "
          f"frequency={bounds(len(indices),length)} gaps={dict(gaps)} "
          f"max raw gap={max(gaps)}")
    for lag, expected in ((100, {434: 2165, 435: 4636}),
                          (752, {3268: 1196, 3269: 4953})):
        spans = Counter(y-x for x, y in zip(indices, indices[lag:]))
        assert spans == expected
        print(f"Raw separations of positives {lag} events apart: {dict(spans)}")
    if show:
        print(*indices)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--indices", action="store_true")
    main(parser.parse_args().indices)
