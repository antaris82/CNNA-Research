"""Finite exact controls and a separate, explicitly numerical clock comparison."""
from fractions import Fraction as F
from math import asin, sin, sqrt, pi


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col))
                       for col in zip(*b)) for row in a)


def transpose(a):
    return tuple(zip(*a))


def scale(s, a):
    return tuple(tuple(s*x for x in row) for row in a)


def add(a, b):
    return tuple(tuple(x+y for x, y in zip(row, other))
                 for row, other in zip(a, b))


def planes():
    identity = ((1, 0), (0, 1))
    rd = ((1, 0), (0, -1))
    hits, total = set(), 0
    for q in range(2, 21):
        for m in range(q+1, 36):
            mu = F(m-q, q*(m-1))
            delta = mu*(1-mu)
            gram = ((mu, 0), (0, 1-mu))
            e = ((mu, 1-mu),)*2
            w = mul(rd, add(scale(2, e), scale(-1, identity)))
            assert mul(mul(transpose(w), gram), w) == gram
            a = add(mul(w, w), scale(-1, identity))
            assert mul(mul(transpose(a), gram), a) == scale(16*delta, gram)
            wr, last, c = identity, F(0), F(1)
            for r in range(1, 19):
                wr = mul(wr, w)
                leak = wr[0][1]**2 * mu / (1-mu)
                assert leak == 4*delta*c*c <= 4*r*r*delta
                assert leak + wr[0][0]**2 == 1
                assert (leak == 0) == ((q, m) in ((2, 3), (3, 9)) and r % 3 == 0)
                if leak == 0:
                    hits.add((q, m))
                    assert wr == identity
                last, c = c, (4*mu-2)*c-last
                total += 1
    assert hits == {(2, 3), (3, 9)}
    assert [(a, b, d) for a, b in hits for c, d in hits if b == c] == [(2, 3, 9)]
    return total


def schur():
    count = 0
    for n in range(1, 9):
        for m in range(1, 10):
            for shift in (-5, 0, 7):
                aa = [F(2*i+1-n, 3) for i in range(n)]
                bb = [F(2*i+1-m+shift, 5) for i in range(m)]
                u, v = sum(aa)/n, sum(bb)/m
                det = (n+1)*(m+1)-1
                x = ((m+1)*sum(aa)+sum(bb))/det
                y = ((n+1)*sum(bb)+sum(aa))/det
                def energy(a, b):
                    return sum((a-i)**2 for i in aa)+sum((b-i)**2 for i in bb)+(a-b)**2
                assert x-y == (u-v)/(1+F(1, n)+F(1, m))
                assert ((x, y) == (u, v)) == (u == v)
                assert energy(x, y) == energy(u, v)-(u-v)**2+(x-y)*(u-v)
                for r, s in ((0, 0), (1, -3), (4, 4), (F(1, 7), F(-2, 5))):
                    assert energy(x+r, y+s)-energy(x, y) == n*r*r+m*s*s+(r-s)**2
                    after = (sum(aa)+(sum(bb)+x+r)/(m+1))/(n+1)
                    assert after-x == F(r, (m+1)*(n+1))
                    count += 1
    return count


def controls():
    t = ((-1, 0), (0, 1))
    s = ((1, 0), (0, 1))
    x = ((1,), (1,))
    p = scale(F(1, 2), add(t, s))
    assert mul(p, x) == ((0,), (1,))
    assert mul(p, p) == p
    tx = x
    for r in range(12):
        sx = x
        for _ in range(12):
            assert (tx == sx) == (r % 2 == 0)
            sx = mul(s, sx)
        tx = mul(t, tx)
    z = (0, 1, 0, 0)
    for n in range(1, 65):
        j, k, l, m = z
        a = j+3*k-7*l
        z = (4*a, 4*(k-21*(j+l)), 16*(m-l)-3*a, -16*(3*l+m)-3*a)
        assert z[2] % 2 == 1
        if n == 3:
            assert z == (5868, -8252, 4815, 3087)


def numerical():
    print("Floating point illustration. Squared hidden error, even moving stride.")
    print("q M r fixed_3 moving")
    for q in (10, 100, 1000, 10000, 100000):
        for m in (q+1, 2*q):
            eps = 2*asin(sqrt((m-q)/(q*(m-1))))
            r = 2*round(pi/(4*eps))
            assert abs(eps*r-pi/2) <= eps
            print(q, m, r, f"{sin(3*eps)**2:.9g}", f"{sin(r*eps)**2:.9g}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Exact active-plane strides", planes())
    print("Exact Schur perturbations", schur())
    controls()
    print("Joined witness and 64 compound iterates passed")
    numerical()
