from fractions import Fraction as Q
from itertools import product
from random import Random

vertices = tuple(range(15))
edges = tuple(range(1, 15))
parent = {e: (e - 1) // 2 for e in edges}


def route(a):
    s = set()
    while a != 0:
        s.add(a)
        a = parent[a]
    return s


def path(a, b):
    return route(a) ^ route(b)


def green(a, x, y):
    return Q(len(path(a, x)) + len(path(a, y)) - len(path(x, y)), 2)


def flux(a, q, e):
    return sum(q[x] for x in vertices if e in path(a, x))


def pair(a, q, r):
    return sum(q[x] * r[y] * green(a, x, y) for x, y in product(vertices, repeat=2))


def dipole(x, y, m):
    return [(int(v == x) - int(v == y)) * m for v in vertices]


def drop(q, e):
    return sum(q[x] * (int(e in route(parent[e])) - int(e in route(x))) for x in vertices)


def voltage(q, a, x):
    return sum(q[v] * green(a, x, v) for v in vertices)


n = 0
for a, x, y in product(vertices, repeat=3):
    q = dipole(x, y, Q(-3, 5))
    s = [drop(q, e) for e in edges]
    assert {e for e, value in zip(edges, s) if value != 0} == path(x, y)
    assert sum(value**2 for value in s) == Q(9, 25) * len(path(x, y))
    assert voltage(q, a, x) - voltage(q, a, y) == Q(-3, 5) * len(path(x, y))
    n += 1
print(f"dipole_support_energy_read={n}")

rng = Random(110)
for _ in range(520):
    a, b = rng.sample(vertices, 2)
    q = [Q(rng.randrange(-7, 8), 3) for _ in vertices]
    r = [Q(rng.randrange(-7, 8), 3) for _ in vertices]
    r[0] += sum(q) - sum(r)
    w = Q(rng.randrange(-5, 11), 5)
    d = [u - v for u, v in zip(q, r)]
    z = [w * u + (1 - w) * v for u, v in zip(q, r)]
    assert pair(a, q, r) == sum(flux(a, q, e) * flux(a, r, e) for e in edges)
    assert w * pair(a, q, q) + (1 - w) * pair(a, r, r) - pair(a, z, z) == w * (1 - w) * pair(a, d, d)
    assert pair(a, d, d) == pair(b, d, d)
print("distributed_pair_variance_gauge=520")

q, r = dipole(3, 4, Q(1)), dipole(5, 6, Q(1))
assert all(e not in path(3, 4) for e in path(5, 6))
assert sum(drop(q, e) * drop(r, e) for e in edges) == 0
assert sum(drop(q, e) * drop(dipole(4, 3, Q(1)), e) for e in edges) == -2
assert sum(drop(q, e) * drop(q, e) for e in edges) == 2
assert len(path(3, 4)) == 2
d1, d2 = dipole(0, 3, Q(1)), dipole(0, 4, Q(1))
q1 = sum(drop(d1, e) * drop(d2, e) for e in edges)
assert q1 == 1
print("signed_overlap_disjoint_sibling=5")
