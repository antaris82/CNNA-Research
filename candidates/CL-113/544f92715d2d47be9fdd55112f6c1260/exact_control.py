from fractions import Fraction as Q
from itertools import product, combinations

parent = {1: 0, 2: 0, 3: 1, 4: 1, 5: 2, 6: 2}


def path(x):
    out = set()
    while x:
        out.add(x)
        x = parent[x]
    return out


def inv(m):
    n = len(m)
    a = [list(row) + [Q(i == j) for j in range(n)] for i, row in enumerate(m)]
    for j in range(n):
        k = next(k for k in range(j, n) if a[k][j])
        a[j], a[k] = a[k], a[j]
        a[j] = [v / a[j][j] for v in a[j]]
        for k in range(n):
            if k != j:
                a[k] = [v - a[k][j]*w for v, w in zip(a[k], a[j])]
    return [row[n:] for row in a]


checks = 0
for a, B, e, r in product(range(7), [[x for x in range(7)], [3, 4, 5, 6], [1]], parent, [Q(1, 7), Q(1), Q(13, 5)]):
    B = [x for x in B if x != a]
    if not B:
        continue
    use = [path(a) ^ path(x) for x in B]
    chi = [Q(e in v) for v in use]
    g = [[Q(len(u & v)) for v in use] for u in use]
    w = [[sum((r if f == e else Q(1)) for f in u & v) for v in use] for u in use]
    n = len(B)
    assert all(w[i][j] == g[i][j] + (r-1)*chi[i]*chi[j] for i,j in product(range(n),repeat=2))
    K, L = inv(g), inv(w)
    u = [sum(k*c for k,c in zip(row,chi)) for row in K]
    z = sum(c*x for c,x in zip(chi,u))
    assert 0 <= z <= 1
    if n == 6:
        assert z == 1
    d = 1+(r-1)*z
    assert d > 0
    assert all(L[i][j] == K[i][j] - ((r-1)/d)*u[i]*u[j] for i,j in product(range(n),repeat=2))
    checks += 1
print(f"rank_one_inverse_and_leverage={checks}")

def distance(x,y,e,r):
    return sum((r if f == e else Q(1)) for f in path(x)^path(y))

checks = 0
for (a,b,c,d),e,r in product(combinations(range(7),4),parent,[Q(1,7),Q(1),Q(13,5)]):
    m = lambda x,y: distance(x,y,e,r)
    t = sorted([m(a,b)+m(c,d),m(a,c)+m(b,d),m(a,d)+m(b,c)])
    assert t[1] == t[2]
    checks += 1
print(f"weighted_tree_four_point={checks}")
