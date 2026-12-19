from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, isqrt

Z = Q(0)
O = Q(1)
W = 4


def dot(a, b):
    return sum((x*y for x, y in zip(a, b)), Z)


def image(m, x):
    return tuple(dot(row, x) for row in m)


def dual(row, m):
    return tuple(dot(row, col) for col in zip(*m))


@lru_cache(maxsize=None)
def words(width, depth):
    return tuple(product(range(width), repeat=depth))


@dataclass(frozen=True)
class Machine:
    step: tuple
    root: tuple
    read: tuple

    @lru_cache(maxsize=None)
    def state(self, w):
        if not w:
            return self.root
        return image(self.step[w[-1]], self.state(w[:-1]))

    def value(self, w):
        return dot(self.read, self.state(w))


def mean_matrix(m):
    return tuple(tuple(sum(col, Z)/len(m.step) for col in zip(*rows))
                 for rows in zip(*m.step))


def tail_row(m, a):
    """Solve t = (read+t) A directly, column-by-column."""
    t = []
    for j in range(len(m.root)):
        rhs = dot(m.read, tuple(row[j] for row in a))
        rhs += sum((t[i]*a[i][j] for i in range(j)), Z)
        t.append(rhs/(O-a[j][j]))
    t = tuple(t)
    assert t == dual(tuple(x+y for x, y in zip(m.read, t)), a)
    return t


def restrict(m, anchor, q):
    return Machine(m.step[:q], m.state(anchor), m.read)


def place(m, prefix):
    n = len(m.root)
    zero = (Z,)*n
    # Mask all letters outside the cut before injecting the prefix states.
    a = m.step + ((zero,)*n,)*(W-len(m.step))
    d = Machine(a, m.root, m.read)
    for symbol in reversed(prefix):
        a = tuple(tuple(row+(d.root[i] if c == symbol else Z,)
                        for i, row in enumerate(mat)) + ((Z,)*(n+1),)
                  for c, mat in enumerate(d.step))
        d = Machine(a, (Z,)*n+(O,), d.read+(Z,))
        n += 1
    return d


def project(m):
    n = len(m.root)
    q = len(m.step)
    a = mean_matrix(m)
    tail = tail_row(m, a)
    rows = []
    for mat in m.step:
        read_c = dual(m.read, mat)
        tail_c = dual(tail, mat)
        feed = tuple((O-O/q)*(u+v-z) for u, v, z in zip(read_c, tail_c, tail))
        rows.append(((O/q,)+feed,)+tuple((Z,)+row for row in mat))
    return Machine(tuple(rows), (Z,)+m.root, (O,)+(Z,)*n)


def reflect(p, m):
    n = len(p.root)
    t = len(m.root)
    steps = tuple(tuple(row+(Z,)*t for row in lp)+tuple((Z,)*n+row for row in lm)
                  for lp, lm in zip(p.step, m.step))
    return Machine(steps, p.root+m.root, tuple(2*x for x in p.read)+tuple(-x for x in m.read))


def main():
    m = place(Machine(tuple(((Q(1, 2), Q(y)), (Z, Z)) for y in (1, -1)),
                      (Z, O), (O, Z)), ())
    checked = 0
    outside = 0
    for anchor, q in [((), 3), ((0,), 2), ((1,), 4), ((0, 0), 2), ((), 4)]:
        local = restrict(m, anchor, q)
        a = mean_matrix(local)
        tail = tail_row(local, a)

        @lru_cache(maxsize=None)
        def potential(w):
            return sum((-local.value(w[:k+1]) for k in range(len(w))), Z)

        @lru_cache(maxsize=None)
        def boundary(w):
            return potential(w)-dot(tail, local.state(w))

        @lru_cache(maxsize=None)
        def oracle(w):
            if not w:
                return Z
            return (oracle(w[:-1])+(q-1)*(boundary(w[:-1])-boundary(w)))/q

        for n in range(3):
            for w in words(q, n):
                row = local.read
                for d in range(1, 4):
                    row = dual(row, a)
                    brute = sum((local.value(w+u) for u in words(q, d)), Z)/q**d
                    assert dot(row, local.state(w)) == brute
                    checked += 1

        placed = place(project(local), anchor)
        r = reflect(placed, m)
        for n in range(1, 5):
            for w in words(W, n):
                rel = w[len(anchor):]
                active = w[:len(anchor)] == anchor and bool(rel) and all(c < q for c in rel)
                expected = oracle(rel) if active else Z
                assert placed.value(w) == expected
                assert r.value(w) == 2*expected-m.value(w)
                outside += not active
                checked += 2
        m = r

    arithmetic = 0
    for p in range(2, 4098):
        q = p+1
        lam = Q(p-1, p**3)
        a = Q(p*p-1, p*p)
        alpha2 = a*a/(1-lam)
        beta2 = Q(p*p+p-1, p*(p**3-p+1))
        assert alpha2 > 0 and beta2 > 0 and alpha2+beta2 == 1
        assert Q(3, 2) <= 2-4*lam < 2
        c, d = p**3-p+1, q**3-q+1
        assert gcd(p, (p-1)*c*d) == gcd(c, p*(p-1)*d) == 1
        x = p*(p-1)*c*d
        assert isqrt(x)**2 != x
        assert Q(1, p*q) == Q(1, p)-Q(1, q)
        arithmetic += 1
    print(f"register identities: {checked}; omitted edges checked: {outside}")
    print(f"exact arithmetic controls: {arithmetic} start arities")
    print("Finite controls only; no operator-norm density or all-word assertion inferred from samples.")


if __name__ == "__main__":
    main()
