"""Exact finite Gram check for the joined-star comparison. Run with Python 3."""
from fractions import Fraction as F
from random import Random


def require(test, name):
    if not test:
        raise ArithmeticError(name)


def transpose(a):
    return tuple(zip(*a))


def dot(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True) if a and b), F())


def apply(a, x):
    return tuple(dot(row, x) for row in a)


def mul(a, b):
    cols = transpose(b)
    return tuple(tuple(dot(row, col) for col in cols) for row in a)


def lin(c, x, d, y):
    return tuple(c * a + d * b for a, b in zip(x, y, strict=True))


def blend(c, a, d, b):
    return tuple(lin(c, x, d, y) for x, y in zip(a, b, strict=True))


def unit(n):
    return tuple(tuple(F(i == j) for j in range(n)) for i in range(n))


def positive_inverse(g):
    # Positive diagonal pivots of symmetric elimination verify definiteness.
    require(g == transpose(g), "Gram symmetry")
    n = len(g)
    a = [row + e for row, e in zip(g, unit(n))]
    for j in range(n):
        pivot = a[j][j]
        require(pivot > 0, "positive Gram pivot")
        a[j] = tuple(x / pivot for x in a[j])
        for i in range(n):
            if i != j:
                a[i] = lin(1, a[i], -a[i][j], a[j])
    inverse = tuple(row[n:] for row in a)
    require(mul(g, inverse) == unit(n), "exact inverse")
    return inverse


def build():
    p, q, m = 2, 3, 9
    a = F((p - 1) * (q - p), p * p * (q - 1))
    b = F((q - 1) * (m - q), q * q * (m - 1))
    c = -F(p - 1, p * (q - 1))
    old = F(p - 1, p * p * q) * (1 - F(q - 1, m - 1))
    mu = F(m - q, q * (m - 1))
    # Basis X, D1 X, sibling, fresh ternary contrast C, E1 C, packet, z, y.
    # E1 C has coefficients (-1/2,-1/2,1) on the three orthogonal branches.
    g = [list(row) for row in unit(8)]
    g[1][1] = g[2][2] = a
    g[4][4], g[5][5] = mu, q * b
    for i, j, val in (
        (0, 1, a), (0, 2, a), (0, 3, c), (0, 4, -old), (0, 5, p * old),
        (1, 3, c), (1, 4, c * mu), (3, 4, mu)
    ):
        g[i][j] = g[j][i] = val
    gram = tuple(map(tuple, g))
    positive_inverse(gram)
    eye = unit(len(gram))
    x, shared, sibling, contrast, projected, packet, z, y = eye

    def project(*basis):
        cols = transpose(basis)
        dual = mul(basis, gram)
        inv = positive_inverse(mul(dual, cols))
        result = mul(cols, mul(inv, dual))
        require(mul(result, result) == result, "idempotence")
        require(mul(gram, result) == mul(transpose(result), gram), "self-adjointness")
        return result

    d0 = project(x, z)
    d1 = project(shared, contrast, z, y)
    e0 = project(shared, sibling, contrast, z, y)
    e1 = project(lin(1, shared, -c, contrast), projected, packet, z, y)

    def reflection(projection):
        return blend(2, projection, -1, eye)

    def turn(parent, children):
        w = mul(reflection(parent), reflection(children))
        require(mul(transpose(w), mul(gram, w)) == gram, "isometric turn")
        return w

    def cube(w):
        return mul(w, mul(w, w))

    w0, w1 = turn(d0, e0), turn(d1, e1)
    t, s = cube(w0), cube(w1)
    require(mul(t, t) == mul(s, s) == eye, "six turns")
    require(mul(d0, t) == d0 and mul(d1, s) == d1, "parent return")
    require(mul(t, s) == mul(s, t), "triple commutation")
    mean = blend(F(1, 2), t, F(1, 2), s)
    require(mul(mean, mean) == mean, "mean projection")
    require(mul(gram, mean) == mul(transpose(mean), gram), "mean symmetry")
    return gram, eye, d1, e0, w0, w1, mean


def main():
    gram, eye, d1, e0, w0, w1, mean = build()
    x, _, _, _, _, r, z, y = eye
    zero = (F(0),) * len(x)

    def pair(a, b):
        return dot(a, apply(gram, b))

    def reading(a):
        return pair(x, apply(d1, a))

    def keep(a):
        return apply(mean, a)

    def opposite(a):
        return tuple(-v for v in a)

    require(keep(y) == keep(r) == zero and keep(z) == z, "discard and retain")
    require(apply(w0, y) == opposite(y) and apply(w1, y) == y, "old erased mode")
    require(apply(w1, r) == opposite(r), "packet sign")
    require(apply(w0, apply(w1, r)) != apply(w1, apply(w0, r)), "turn order")
    recovered = keep(apply(w0, r))
    require(reading(r) == 0 and reading(recovered) == F(-1, 32), "reactivation")
    plus, minus = lin(1, z, 1, r), lin(1, z, -1, r)
    require(pair(plus, plus) == pair(minus, minus), "equal energy")
    require(keep(plus) == keep(minus) == z, "equal initial read")
    a, b = keep(apply(w0, plus)), keep(apply(w0, minus))
    require(a != b and a != opposite(b), "separation up to sign")
    require(pair(z, a) == pair(z, b) == 1, "reference unchanged")
    require(reading(a) == -reading(b) == F(-1, 32), "relative signs")

    e = lin(1, eye[1], -1, eye[2])
    require(keep(e) == zero and keep(apply(w1, e)) != zero, "child witness")
    a1, b1 = lin(1, z, 1, e), lin(1, z, -1, e)
    require(pair(a1, a1) == pair(b1, b1) and keep(a1) == keep(b1), "child references")
    ca, cb = keep(apply(w1, a1)), keep(apply(w1, b1))
    require(ca != cb and ca != opposite(cb), "child separation")
    u, v = plus, minus
    for _ in range(128):
        require(keep(u) == keep(v) == z, "waiting")
        a0, b0 = keep(apply(w0, u)), keep(apply(w0, v))
        require(a0 != b0 and a0 != opposite(b0), "switch")
        u, v = apply(w1, u), apply(w1, v)
    print("child witness and 128 switch delays verified")

    def rank(rows):
        pivots = {}
        for row in rows:
            for j, basis in pivots.items():
                row = lin(1, row, -row[j], basis)
            for j, entry in enumerate(row):
                if entry:
                    pivots[j] = tuple(x / entry for x in row)
                    break
        return len(pivots)

    for name, first, second in (("parent-child", w0, w1), ("child-parent", w1, w0)):
        prefix = mul(second, first)
        two = mean + mul(mean, first)
        three = two + mul(mean, prefix)
        base = rank(three)
        common = mean + mul(mean, w0) + mul(mean, w1)
        require(rank(common + mul(common, w0) + mul(common, w1)) == rank(common),
                "common invisible subspace invariant")
        require(rank(three + mul(common, prefix)) == base, "determined after switch")
        print(name, "ranks for one, two, three reads", rank(mean), rank(two), base)

    rng = Random(2319)
    seeds = [zero, *eye, opposite(r), plus, minus]
    seeds.extend(tuple(F(rng.randint(-8, 8), rng.randint(1, 7)) for _ in eye)
                 for _ in range(32))
    steps = 9
    for name, w, q in (("W0", w0, e0), ("W1", w1, blend(1, eye, -1, e0))):
        good = 0
        mismatched = 0
        wrong_q = blend(1, eye, -1, q)
        for state in seeds:
            actual = [keep(state)]
            for _ in range(steps + 1):
                state = apply(w, state)
                actual.append(keep(state))
            u, v = actual[:2]
            alt_term = apply(w, apply(wrong_q, v))
            alt_mirror = lin(2, apply(wrong_q, u), -1, u)
            if keep(lin(2, alt_term, -1, alt_mirror)) != actual[2]:
                mismatched += 1
            for j in range(steps):
                term = apply(w, apply(q, v))
                mirror = lin(2, apply(q, u), -1, u)
                u, v = v, keep(lin(2, term, -1, mirror))
                require((u, v) == (actual[j + 1], actual[j + 2]), "two-read update")
                good += 1
            require(actual[3:] == actual[:-3], "three-read return")
        require(mismatched > 0, "swapped projection must fail")
        print(f"{name}: {len(seeds)} initial vectors, {good} exact predicted pairs,"
              f" {mismatched} failed first predictions with swapped projection")
    print(f"packet: <X,r>={pair(x, r)}, recovered reading={reading(recovered)}")
    print(f"z+r, z-r: energy={pair(plus, plus)}, readings={reading(a)}, {reading(b)}")
    print("individual turns differ on r, completed triples commute")


if __name__ == "__main__":
    main()
