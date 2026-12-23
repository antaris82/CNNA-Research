#!/usr/bin/env python3
"""Independent exact checks of both CL-291 layers, under Python 3. No external packages."""
from fractions import Fraction as Q


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def neg(a):
    return (-a[0], -a[1])


def mul(a, b):
    # rational coefficient, sqrt(7) coefficient
    return (a[0]*b[0]+7*a[1]*b[1], a[0]*b[1]+a[1]*b[0])


def rot(u, v):
    return (add(mul(u[0], v[0]), neg(mul(u[1], v[1]))),
            add(mul(u[1], v[0]), mul(u[0], v[1])))


Z = (Q(0), Q(0))
ONE = (Q(1), Q(0))
DARK = (Z, Z)
U = (ONE, Z)
TURN = (Z, ONE)
INV = (Z, neg(ONE))


def layer(f, offset, rotation):
    # The disjoint gates pair the right coordinate at j with the left at j+offset.
    g = {}
    for j in set(f).union(i-offset for i in f):
        k = j+offset
        r, l = rot(rotation, (f.get(j, DARK)[0], f.get(k, DARK)[1]))
        g.setdefault(j, [Z, Z])[0] = r
        g.setdefault(k, [Z, Z])[1] = l
    return {i: tuple(q) for i, q in g.items() if tuple(q) != DARK}


def word(f, z, v):
    f = layer(f, 0, rot(TURN, z))
    return layer(f, -1, rot(v, INV))


def weight(q):
    return add(mul(q[0], q[0]), mul(q[1], q[1]))


def total(f):
    r = Z
    for q in f.values():
        r = add(r, weight(q))
    return r


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for sign in (-1, 1):
        coin = ((Q(1, 8), Q(0)), (Q(0), Q(3*sign, 8)))
        assert weight(coin) == ONE
        for j in (-9, 0, 7):
            f = {j: U}
            g = {j: U}
            for d in range(1, 17):
                f = word(f, coin, coin)
                g = word(g, TURN, U)
                assert total(f) == total(g) == ONE
                assert min(f) == j-d and max(f) == j+d
                assert set(g) <= {j-1, j, j+1}
                scale = Q(1, 64)**d
                assert f[j+d] == ((scale, 0), Z)
                assert f[j-d] == (Z, (0, 3*sign*scale))
                edge = add(weight(f[j+d]), weight(f[j-d]))
                assert edge == (Q(1, 64)**(2*d-1), 0)
                if j == 0 and sign == 1 and d <= 4:
                    print("distance", d, "joint front weight", edge[0])
    # Deliberately include a dark source sample and asymmetric propagation distances.
    q = [U, TURN, DARK, coin, (ONE, ONE), (neg(ONE), Z)]
    f = {0: q[0]}
    for n, (r, l) in enumerate(q[1:], 1):
        f[-n], f[n] = (r, Z), (Z, l)
    initial = total(dict(enumerate(q)))
    for n in range(20):
        assert total(f) == initial
        for a in range(9):
            sent = q[n-a] if 0 <= n-a < len(q) else DARK
            assert f.get(a, DARK)[0] == sent[0]
            assert f.get(-a, DARK)[1] == sent[1]
        f = word(f, U, U)
    print("Both signs, three launches, trap, train and energy checks passed.")


if __name__ == "__main__":
    check()
