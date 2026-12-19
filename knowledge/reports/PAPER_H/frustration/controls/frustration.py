"""Finite checks in the previous Gram model and on two floating centers."""
import sys
from pathlib import Path
from fractions import Fraction as F
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "reactivation" / "controls"))
from reactivation import apply, blend, build, dot, lin, mul, require


def responses():
    g, eye, p, u, w0, w1, mean = build()
    t = mul(w0, mul(w0, w0))
    s = mul(w1, mul(w1, w1))
    c = blend(F(1, 2), t, -F(1, 2), s)
    require(mul(p, u) == mul(u, p) == p, "shared subspace")

    def norm(a):
        return dot(a, apply(g, a))

    def cost(a):
        return norm(apply(c, a))

    def diff(a, b):
        return lin(1, a, -1, b)

    def loss(a, b):
        return norm(apply(u, diff(b, apply(t, a)))) + norm(apply(p, diff(b, apply(s, a))))

    _, a, b, _, _, r, z, y = eye
    e = diff(a, b)
    delta = norm(r) - norm(e)
    x = lin(1, r, (delta-1)/2, y)
    v = lin(1, e, (delta+1)/2, y)
    require(norm(x) == norm(v) == cost(x) == cost(v) and apply(mean, x) == apply(mean, v), "summary")
    require(cost(y) == cost(apply(w0, y)) == cost(apply(w1, y)) == 1 and cost(z) == 0, "tie")
    require(cost(r) > 0 and loss(r, apply(t, r)) == 0, "regional packet")
    for a, first in [(x, True), (v, False)]:
        left, right = cost(apply(w0, a)), cost(apply(w1, a))
        require(left < right if first else right < left, "strict choice")
        print(f"E = F = {norm(a)}, next costs parent {left}, child {right}")
    rng = Random(235240)

    def draw():
        return tuple(F(rng.randint(-9, 9), rng.randint(1, 11)) for _ in eye)

    for _ in range(128):
        a, b = draw(), draw()
        star = diff(apply(t, a), apply(p, apply(c, a)))
        rem = diff(b, star)
        gap = 2*norm(apply(p, apply(c, a)))
        require(loss(a, star) == gap, "attained")
        require(loss(a, b) == gap + norm(apply(u, rem)) + norm(apply(p, rem)), "regional excess")
        full = norm(diff(b, apply(t, a))) + norm(diff(b, apply(s, a)))
        require(full == 2*(cost(a) + norm(diff(b, apply(mean, a)))), "full excess")
    print("128 exact input and output comparisons")


def centers(n, m, u, v):
    def energy(x, y):
        return n*(x-u)**2 + m*(y-v)**2 + (x-y)**2
    gap = (u-v)/(1+F(1, n)+F(1, m))
    require(energy(u-gap/n, v+gap/m) == (u-v)*gap, "static gap")
    x, y = u, v
    last = None
    for step in range(12):
        left, right = (n*u+y)/(n+1), (m*v+x)/(m+1)
        dl = energy(x, y)-energy(left, y)
        dr = energy(x, y)-energy(x, right)
        if not step:
            require(dl == (u-v)**2/(n+1) and dr == (u-v)**2/(m+1), "initial drops")
        elif u != v:
            require((dl == 0 < dr) if last else (dr == 0 < dl), "alternation")
        else:
            require(dl == dr == 0, "balance")
        last = dl >= dr
        x, y = (left, y) if last else (x, right)


if __name__ == "__main__":
    responses()
    for i in range(1, 9):
        for j in range(1, 9):
            for d in [F(-2, 3), F(0), F(5, 7)]:
                centers(i, j, F(1, 5), F(1, 5)+d)
    print("192 Schur cases with 12 updates each")
