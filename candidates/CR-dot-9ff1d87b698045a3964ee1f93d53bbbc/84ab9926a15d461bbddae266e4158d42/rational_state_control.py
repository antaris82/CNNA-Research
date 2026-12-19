from fractions import Fraction as Q
from itertools import product
from math import isqrt


def dot(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True)), Q(0))


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def mv(M, v):
    return [dot(row, v) for row in M]


def vm(v, M):
    return [dot(v, col) for col in zip(*M)]


def mm(A, B):
    return [vm(r, B) for r in A]


def solve(A, b):
    C = [list(r) + [x] for r, x in zip(A, b, strict=True)]
    m, n = len(A), len(A[0])
    pivots = []
    for j in range(n):
        k = len(pivots)
        i = next((i for i in range(k, m) if C[i][j]), None)
        if i is None:
            continue
        C[k], C[i] = C[i], C[k]
        lead = C[k][j]
        C[k] = [x / lead for x in C[k]]
        for i in range(m):
            if i != k and C[i][j]:
                ratio = C[i][j]
                C[i] = [x - ratio * y for x, y in zip(C[i], C[k], strict=True)]
        pivots.append(j)
    assert all(any(row[:-1]) or not row[-1] for row in C)
    z = [Q(0)] * n
    for i, j in enumerate(pivots):
        z[j] = C[i][-1]
    assert mv(A, z) == b
    return z


def eigenone(A, v):
    n = len(v)
    U = [[a - b for a, b in zip(r, t, strict=True)] for r, t in zip(A, eye(n), strict=True)]
    B, C = eye(n), U
    k = n
    while k:
        if k & 1:
            B = mm(B, C)
        k //= 2
        if k:
            C = mm(C, C)
    z = solve(mm(B, B), mv(B, v))
    c = [a - b for a, b in zip(v, mv(B, z), strict=True)]
    assert not any(mv(B, c))
    return c


def row_state(F, w):
    u, M, _ = F
    for i in w:
        u = vm(u, M[i])
    return u


def val(F, w):
    return dot(row_state(F, w), F[2])


def constant(K, c):
    return [Q(1)], [eye(1) for _ in range(K)], [Q(c)]


def lin(a, F, b, G):
    u, M, v = F
    x, N, y = G
    return ([a*t for t in u] + [b*t for t in x],
            [[r + [Q(0)] * len(x) for r in A] + [[Q(0)] * len(u) + r for r in B]
             for A, B in zip(M, N, strict=True)], v+y)


def prefix_gate(F, prefix):
    if not prefix:
        return F
    u, M, v = F
    h, k, d = len(prefix), len(M), len(v)
    T = [[[Q(0)] * (h+d) for _ in range(h+d)] for _ in range(k)]
    for j, i in enumerate(prefix):
        if j+1 < h:
            T[i][j][j+1] = Q(1)
        else:
            T[i][j][h:] = u
    for i in range(k):
        for j in range(d):
            T[i][h+j][h:] = M[i][j]
    return [Q(1)] + [Q(0)] * (h+d-1), T, [Q(0)] * h + v


def boundary_column(F, m):
    _, M, v = F
    d = len(v)
    A = [[sum((M[l][i][j] for l in range(m)), Q(0)) / m for j in range(d)] for i in range(d)]
    return eigenone(A, v)


def lift(K, m, F, prefix):
    r = row_state(F, prefix)
    _, M, v = F
    d = len(v)
    c = boundary_column(F, m)
    root = dot(r, c)
    T = []
    for i in range(K):
        T_i = [[Q(0)] * (d+2) for _ in range(d+2)]
        if i < m:
            for j, t in enumerate(mv(M[i], c)):
                T_i[j][:d] = M[i][j]
                T_i[j][d] = Q(m-1, m) * t
            T_i[d][d] = Q(1, m)
        else:
            T_i[d][d+1] = Q(1)
        T_i[d+1][d+1] = Q(1)
        T.append(T_i)
    H = (r+[root, Q(0)], T, [Q(0)] * d+[Q(1), Q(1)])
    if not prefix:
        return H
    return lin(1, constant(K, root), 1, prefix_gate(lin(1, H, -1, constant(K, root)), prefix))


def drop(F, w, i):
    return val(F, w) - val(F, w+(i,))


def block(K, p, c):
    A = [Q(1) if i == c else -Q(1, p-1) for i in range(K)]
    # On the admitted alphabet this is the depth-one boundary cylinder.
    F = ([Q(1), Q(0)], [[[Q(0), a], [Q(0), Q(1)]] for a in A], [Q(0), Q(1)])
    return lift(K, p, F, ())


def nonsquare(q):
    return isqrt(q.numerator)**2 != q.numerator or isqrt(q.denominator)**2 != q.denominator


def defect(p):
    lam = Q(p-1, p**3)
    return lam*(1-lam)


def main():
    K = 4
    h = block(K, 2, 0)
    cuts = [((), 2), ((0,), 3), ((), 4), ((0,), 4), ((1,), 4)]
    checks = 0
    for pref, m in cuts:
        P = lift(K, m, h, pref)
        b = boundary_column(h, m)
        for k in range(3):
            for w in product(range(m), repeat=k):
                u = pref+w
                s = sum((drop(P, u, i) for i in range(m)), Q(0))
                assert s == (drop(P, u[:-1], u[-1]) if w else 0)
                assert val(P, u) == (Q(1, m)*val(P, u[:-1]) +
                    Q(m-1, m)*dot(row_state(h, u), b) if w else dot(row_state(h, u), b))
                for i in range(m, K):
                    assert val(P, u+(i, 0, 1)) == val(P, u)
                checks += 1
        for n in range(3):
            for v in product(range(K), repeat=n):
                for i in range(K):
                    if v[:len(pref)] != pref or any(t >= m for t in v[len(pref):]+(i,)):
                        assert drop(P, v, i) == 0
                        checks += 1
    d = lift(K, 3, h, (0,))
    raw = lin(1, lift(K, 2, d, ()), -1, d)
    d2 = lift(K, 4, block(K, 3, 0), (0,))
    raw2 = lin(1, lift(K, 3, d2, ()), -1, d2)
    assert drop(raw2, (0,), 3) == -Q(1, 6)

    # These are finite control words, not exhaustive evidence for all words.
    reads = set()
    for word in [(j,) for j in range(len(cuts))] + [(0, 1), (1, 2), (2, 4), (4, 3), (1, 2, 3)]:
        x = raw
        for j in word:
            w, m = cuts[j]
            x = lin(2, lift(K, m, x, w), -1, x)
        reads.add(drop(x, (0,), 3))
    assert reads == {Q(0), Q(1, 32), -Q(1, 32)}
    tested = 0
    for p in range(2, 5000):
        if isqrt(p)**2 != p:
            assert nonsquare(defect(p)/defect(p+1))
            tested += 1
    assert defect(2) == Q(7, 64) and defect(3) == Q(50, 729)
    assert (Q(80, 27)**2)*(defect(2)/defect(3)) == 14
    print(f'{checks} exact harmonic/omission controls; {len(reads)} distinct rational reads in 10 fixed test words; {tested} nonsquare-arity successor checks; PASS')


if __name__ == '__main__':
    main()
