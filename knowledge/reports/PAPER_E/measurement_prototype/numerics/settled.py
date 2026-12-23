#!/usr/bin/env python3
"""H12 stopped rotating trains. Integer enclosures for activation and silent settling."""
from fractions import Fraction
from math import isqrt

P = Fraction(3033, 1024)


def ceil(x, y):
    return -((-x)//y)


def require(ok):
    if not ok:
        raise ArithmeticError('certificate failed or precision insufficient')


class Arm:
    def __init__(self, gain, kappa, scale):
        self.p, self.q = gain.numerator, gain.denominator
        self.kappa, self.scale = kappa, scale
        self.lo = self.hi = self.count = self.starts = 0
        self.pending = []

    def advance(self, low, high):
        self.lo += low
        self.hi += high
        d, q, k = self.scale, self.q, self.kappa
        # The fresh response reads all weights before any of these updates.
        lo = (self.lo-(self.count+1)*d-sum(b for a, b in self.pending))*self.p
        hi = (self.hi-(self.count+1)*d-sum(a for a, b in self.pending))*self.p
        waiting = []
        for a, b in self.pending:
            if k*a >= d:
                self.count += 1
            else:
                require(k*b < d)
                waiting.append((d-ceil((d-a)*(d-k*a)**2, d*d),
                                d-(d-b)*(d-k*b)**2//(d*d)))
        if lo >= d*q:
            self.starts += 1
            self.count += 1
        elif hi > 0:
            require(0 < lo <= hi < d*q)
            self.starts += 1
            waiting.append((lo*(2*d*q-lo)//(d*q*q), ceil(hi*(2*d*q-hi), d*q*q)))
        self.pending = waiting

    def stop(self):
        floor = self.lo//self.scale
        require(floor == self.hi//self.scale)
        before, seeds = self.count, self.starts
        for elapsed in range(100):
            if not self.pending:
                require(self.starts == self.count == seeds >= floor)
                return floor, before, self.count, elapsed
            self.advance(0, 0)
        raise ArithmeticError('supply exceeded')


def run(n, gain, kappa, bits):
    d = 1 << bits
    u = isqrt(63*d*d)
    x, y = d, 0
    arms = [Arm(gain, kappa, d), Arm(gain, kappa, d)]
    for j in range(n):
        # The Euclidean error in (x,y) is at most 2j scaled units.
        require(x*x+y*y <= 4*d*d)
        for arm, sign in zip(arms, (-1, 1)):
            a = d+sign*y
            require(0 < a-2*j <= a+2*j < 2*d)
            for share in (0, 0, 81, 256):
                arm.advance(share*(a-2*j)//674, ceil(share*(a+2*j), 674))
        x, y = (d*x-u*y)//(8*d), (u*x+d*y)//(8*d)
    result = tuple(arm.stop() for arm in arms)
    require(sum(v[0] for v in result) == n-1)
    return result


def angle():
    # Endpoint signs and ranges used in the proof, by rational arithmetic.
    r, s = Fraction(2645751, 10**6), Fraction(2645752, 10**6)
    require(r*r < 7 < s*s)
    for sign, lower, upper, sin_lo, sin_hi in [(1, 7470, 7480, 663, 665),
                                              (-1, 5700, 5715, 820, 822)]:
        l, h = Fraction(lower, 10000), Fraction(upper, 10000)
        a, b = Fraction(sin_lo, 1000), Fraction(sin_hi, 1000)
        require(a*a < 1-h*h < 1-l*l < b*b)
        w, W = (4-3*b-s*h)/8, (4-3*a-r*l)/8
        require(2 < 1000*w < 1000*W < 5)
        require(35 < 100*(4-3*b+r*l)/8 < 100*(4-3*a+s*h)/8 < 55)
        delta = lambda c, q: Fraction(1-sign, 4)+(Fraction(3*sign, 4)-c)/q
        require(0 < min(delta(h, q) for q in (r,s)))
        require(1000*max(delta(l, q) for q in (r,s)) < 2)
        require(81*W/337 < min(delta(l, q) for q in (r,s)))
        require(81*w/337 > max(delta(h, q) for q in (r,s)))


def main():
    angle()
    print('N  g  kappa  A(floor, at stop, settled, extra ticks)  B(same)')
    for n, g, expected in [
        (4, 2, ((1, 0, 2, 1), (2, 2, 2, 0))),
        (346, 280*P, ((172, 172, 172, 0), (173, 173, 174, 1))),
        (80410, 1995*P, ((40204, 40204, 40204, 0), (40205, 40205, 40206, 2))),
    ]:
        ans = run(n, g, 2, 128)
        require(ans == expected)
        print(n, g, 2, *ans, flush=True)


if __name__ == '__main__':
    main()
