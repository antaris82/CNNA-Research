#!/usr/bin/env python3
"""Independent finite scalar replay of the protected train. Python 3, stdlib."""
from fractions import Fraction as R
from typing import NamedTuple


class Q(NamedTuple):
    """a + b sqrt(7)"""
    a: R
    b: R

    def __add__(x, y):
        return Q(x.a + y.a, x.b + y.b)

    def __sub__(x, y):
        return Q(x.a - y.a, x.b - y.b)

    def scale(x, r):
        return Q(x.a*r, x.b*r)

    def sq(x):
        return Q(x.a*x.a + 7*x.b*x.b, 2*x.a*x.b)

    def radical(x):
        return Q(7*x.b, x.a)


zero = Q(R(0), R(0))
blank = zero, zero
c, d = R(-3, 4), R(7, 32)
gain = 2*(c**6 + c**2)
assert gain == R(3033, 2048) and c*c + 2*d == 1


def rotate(x, y):
    return x.scale(c) - y.radical().scale(R(1, 4)), y.scale(c) + x.radical().scale(R(1, 4))


def forward(x, t):
    return x.scale(c) + t.scale(d), t.scale(c) - x.scale(2)


def inverse(e, t):
    return e.scale(c) - t.scale(d), t.scale(c) + e.scale(2)


def prepare(word):
    # Invert the two successive contacts with the transverse mode.
    mouth, memory, feed, pair = zero, zero, [], blank
    for v in reversed(word):
        left, right = pair
        end, temp = inverse(left+right, memory)
        first, memory = inverse(left-right, temp)
        feed = [end, mouth] + feed
        mouth, pair = first, v
    return mouth, memory, feed, pair


def check(n, seed):
    p = seed
    word, expected = [], [zero, zero]
    for _ in range(n):
        word.extend([blank, blank, tuple(z.scale(c**3) for z in p),
                     tuple(z.scale(-c) for z in p)])
        expected = [w + z.sq().scale(gain) for w, z in zip(expected, p)]
        p = rotate(*p)
    a, t, feed, pair = prepare(word)
    energy = a.sq() + t.sq().scale(d/2) + sum((z.sq() for z in feed), zero)
    assert pair == blank and energy == sum(expected, zero)
    assert energy == (seed[0].sq()+seed[1].sq()).scale(n*gain)

    # After loading, only forward contacts are used. No new injection.
    history = [[], []]
    snapshots = [[zero], [zero]]
    for v in word:
        assert v == pair
        for i in range(2):
            history[i].insert(0, pair[i])
            snapshots[i].append(snapshots[i][-1] + pair[i].sq().scale(2))
        u, y, *feed = feed
        j, m = forward(a, t)
        l, t = forward(u, m)
        a, pair = y, ((l+j).scale(R(1, 2)), (l-j).scale(R(1, 2)))
    assert (a, t, feed, pair) == (zero, zero, [], blank)
    assert [v[-1] for v in snapshots] == expected
    for i, stamps in enumerate(snapshots):
        for age in (0, 1, 4, 17):
            vals = [zero]*age + history[i][::-1] + [zero]*3
            if n and seed[i] != zero:
                assert next(j+1 for j, v in enumerate(vals) if v != zero) == 3+age
            received = [zero]
            for z in vals:
                received.append(received[-1] + z.sq().scale(2))
            assert received[age:age+len(stamps)] == stamps
            assert received[-1] == stamps[-1]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this check.")
    one, minus = Q(R(1), R(0)), Q(R(-1), R(0))
    for N in (0, 1, 2, 8, 41):
        for start in [blank, (one, zero), (zero, minus), (one, minus),
                      (one + minus.radical(), one.scale(R(7, 5)))]:
            check(N, start)
    print("25 preparations, two arms, delays 0/1/4/17. Exact scalar checks passed.")
