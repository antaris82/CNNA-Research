#!/usr/bin/env python3
"""H13 first-release schedule at KP = kappa = 2. Compare two event definitions.
All indices are one-based. Time here is a local service index. There is no
propagation delay. The two counters start at zero and admit the first sample
at tick 1. Each block contains two silent samples and two contacts.
"""
from math import isqrt
from typing import NamedTuple


class Record(NamedTuple):
    block: int
    sample: int
    admitted: int
    full: int
    released: int


def require(test):
    if not test:
        raise ArithmeticError('failed certificate or insufficient precision')


def up(a, b):
    return -((-a) // b)


def trace(n, bits, sign):
    d = 1 << bits
    h = isqrt(7 * d * d)
    require(h*h < 7*d*d < (h+1)**2)
    lo = hi = tick = 0
    a, b = 0, 3
    for i in range(n):
        # w = 1/2 + sign * a*sqrt(7)/4**(i+1). The integer recurrence
        # follows from cos(2 theta)=1/8 for the rotating ideal input.
        r, s = sorted((sign*a*h, sign*a*(h+1)))
        div = 1 << (2*i+2)
        r += d*div//2
        s += d*div//2
        require(0 < r <= s < d*div)
        for j, share in enumerate((0, 0, 81, 256), 1):
            tick += 1
            lo += (r*share)//(337*div)
            hi += up(s*share, 337*div)
            if hi <= d:
                continue
            lo -= d
            hi -= d
            require(0 < lo <= hi < d)
            start = tick
            # The first full lamp may already occur on the admission sample.
            if 2*lo >= d:
                first = start
                tick += 1
            else:
                require(2*hi < d)
                x = d - up((d-2*lo)**2, d)
                y = d - (d-2*hi)**2//d
                require(lo <= x <= y < d)
                # With the bank held constant the pending lamp alone evolves.
                # This map is increasing on [0,1/2]. Reject undecided branches.
                while 2*x < d:
                    require(2*y < d)
                    tick += 1
                    xx = d - up((d-x)*(d-2*x)**2, d*d)
                    yy = d - (d-y)*(d-2*y)**2//(d*d)
                    require(x < xx <= yy < d)
                    x, y = xx, yy
                tick += 1
                first = tick
            yield Record(i+1, j, start, first, tick)
        a, b = b, b-16*a


def pairs(arms, key, delta):
    # Positive delta means the B counter reads delta more than the A counter.
    b = {getattr(rec, key): rec for rec in arms[1]}
    require(len(b) == len(arms[1]))
    return [(rec, b[t]) for rec in arms[0] if (t := getattr(rec, key)+delta) in b]


def audit(n=6000):
    arms = [list(trace(n, 96, sign)) for sign in (-1, 1)]
    require(arms == [list(trace(n, 192, sign)) for sign in (-1, 1)])
    require(sorted(r.block for arm in arms for r in arm) == list(range(2, n+1)))
    for label, rs in zip('AB', arms):
        waits = [r.released-r.admitted for r in rs]
        print(label, 'records, holds, longest, full on admission',
              len(rs), sum(waits), max(waits), sum(r.full == r.admitted for r in rs))
    for key in ('full', 'released'):
        print(key, 'delta, number of pairs, first A and B records')
        for delta in range(-4, 5):
            match = pairs(arms, key, delta)
            require(match and all(a.block != b.block for a, b in match))
            print(delta, len(match), *match[0])


if __name__ == '__main__':
    audit()
