#!/usr/bin/env python3
"""Exact finite tests for Paper E. Use Python 3.10+ and the standard library."""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q


@dataclass(frozen=True)
class K:
    """a+b*sqrt(7). Scalars accepted on both sides are rational."""
    a: Q = Q(0)
    b: Q = Q(0)

    def __add__(self, x):
        if isinstance(x, K):
            return K(self.a+x.a, self.b+x.b)
        return K(self.a+x, self.b)

    __radd__ = __add__

    def __neg__(self):
        return K(-self.a, -self.b)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        if isinstance(x, K):
            return K(self.a*x.a + 7*self.b*x.b, self.a*x.b+self.b*x.a)
        return K(self.a*x, self.b*x)

    __rmul__ = __mul__

    def positive(self):
        if self.a >= 0:
            return self.b >= 0 and self != K() or self.a*self.a > 7*self.b*self.b
        return self.b > 0 and 7*self.b*self.b > self.a*self.a


c, d = Q(-3,4), K(Q(0), Q(1,4))
mu, gain = Q(7,64), Q(3033,2048)
unit = K(Q(1))
zero = K()


def rotate(q):
    x, y = q
    return c*x-d*y, d*x+c*y


def register(q):
    # PortBridge.pulse, RunStages.local_balance, RegisterHistory.packets.
    # The input signs are those of NullPair.profile.
    a, b = q[0], -q[1]
    x, y = c*(a+b), c*(a-b)
    inputs = (c*x, 4*mu*x+c*y, -c*x+4*mu*y, -c*y)
    memory = zero
    out = []
    for u in inputs:
        e, updated = c*u + 2*mu*memory, -2*u + c*memory
        assert e*e + mu*updated*updated == u*u + mu*memory*memory
        memory = updated
        out.append(e)
    assert memory == zero
    rows = [((out[j]+out[j+1])*Q(1,2), (out[j+1]-out[j])*Q(1,2))
            for j in (2, 0)]
    A = 2*sum(u*u for u, _ in rows)
    B = 2*sum(v*v for _, v in rows)
    tau = 2*sum(u*v for u, v in rows)
    assert (A, B, tau) == (gain*a*a, gain*b*b, -gain*a*b)
    assert A*B == tau*tau
    return A+B, A-B, 2*tau, zero


def metric(v, w):
    return v[0]*w[0] - sum(x*y for x, y in zip(v[1:], w[1:]))


def frame(v):
    # An axial boost with u=2, v=1/2, then a cyclic permutation of spatial axes.
    t, x, y, w = v
    T, X = (5*t+3*x)*Q(1,4), (3*t+5*x)*Q(1,4)
    assert T+X == 2*(t+x) and T-X == Q(1,2)*(t-x)
    return T, y, w, X


def trial(seed, powers):
    series, deposits = [], []
    q = seed
    for _ in range(len(powers)+3):
        deposits.append(tuple(x*x*Q(1,2) for x in q))
        v = register(q)
        f = frame(v)
        series.append(f)
        assert metric(f,f) == zero
        q = rotate(q)
        t, x, y, w = v
        assert register(q) == (t, *rotate(rotate((x,y))), w)
        # Both analyzers are transformed with the polarization.
        for anchor, component in zip(((unit,zero), (zero,unit)), q):
            screen = frame((zero,zero,*q))
            detector = frame((zero,zero,*anchor))
            assert -metric(screen, detector) == component
    W = register(seed)[0]
    capacity = sum(deposits[0], zero)
    assert W == 2*gain*capacity
    axes = (frame((unit,-unit,zero,zero)), frame((unit,unit,zero,zero)))
    for k in range(4):
        X = (zero,)*4
        accumulated = [zero,zero]
        counts = [0,0]
        for n, (_, sine) in enumerate(powers):
            a, b = series[k], series[k+n]
            gap = tuple(u-v for u,v in zip(a,b))
            assert metric(a,b) == 2*sine*sine*W*W
            assert metric(gap,gap) == -4*sine*sine*W*W
            defect = d*d*(n*n*W*W-metric(X,X))
            assert defect == sine*sine*W*W
            assert not (defect-W*W).positive()
            active = W != zero
            assert defect.positive() == (n > 0 and active)
            assert (-metric(gap,gap)).positive() == (n > 0 and active)
            assert metric(X,X).positive() == (n >= 2 and active)
            for i, axis in enumerate(axes):
                measured = Q(1,2)*metric(X,axis)
                assert measured == 2*gain*accumulated[i]
                if active:
                    if not ((counts[i]+1)*capacity-accumulated[i]).positive():
                        counts[i] += 1
                    residue = measured-counts[i]*W
                    assert not (-residue).positive() and (W-residue).positive()
                accumulated[i] += deposits[k+n][i]
            X = tuple(u+v for u,v in zip(X,b))


def main():
    if not __debug__:
        raise SystemExit("Run without -O so all tests are enabled.")
    args = ArgumentParser(description=__doc__)
    args.add_argument("--max-lag", type=int, default=32)
    n = args.parse_args().max_lag
    if n < 1:
        args.error("--max-lag must be positive")
    powers = [(unit, zero)]
    for _ in range(n):
        powers.append(rotate(powers[-1]))
    seeds = ((unit,-unit), (unit,zero), (unit+d,2*unit-d), (zero,zero))
    for seed in seeds:
        trial(seed, powers)
    print(f"PASS: {len(seeds)} seeds, 4 offsets each, lags 0..{n}, exact Q(sqrt(7))")
    print("Normalized by W^2 for W > 0. Entries are metric products of readings.")
    print("lag  cross  difference^2  segment^2")
    for t, (_, sine) in enumerate(powers[:9]):
        sq = sine*sine
        assert sq.b == 0
        print(t, 2*sq.a, -4*sq.a, t*t-Q(16,7)*sq.a)


if __name__ == "__main__":
    main()
