from fractions import Fraction
from itertools import product

words = [w for k in range(3) for w in product(range(2), repeat=k)]
cuts = [w for k in range(1, 4) for w in product(range(2), repeat=k)]

def prefixes(u, t):
    return len(u) < len(t) and t[:len(u)] == u

def coefficient(u, v):
    if u == v:
        return Fraction(0)
    return sum((Fraction(1, 8 * 2 ** (2 * len(t) - len(u) - len(v) - 2)) ** 2
                for t in cuts if prefixes(u, t) and prefixes(v, t)), Fraction(0))

W = [[coefficient(u, v) for v in words] for u in words]
L = [[sum(W[i]) if j == i else -W[i][j] for j in range(1, 7)] for i in range(1, 7)]
A = [row + [Fraction(i == j) for j in range(6)] for i, row in enumerate(L)]
for j in range(6):
    p = next(p for p in range(j, 6) if A[p][j])
    A[p], A[j] = A[j], A[p]
    A[j] = [x / A[j][j] for x in A[j]]
    for i in range(6):
        if i != j:
            A[i] = [x - A[i][j] * y for x, y in zip(A[i], A[j])]
G = [row[6:] for row in A]
for U, V in [(L, G), (G, L)]:
    assert all(sum(U[i][k] * V[k][j] for k in range(6)) == (i == j)
               for i in range(6) for j in range(6))

def green(i, j):
    return G[i - 1][j - 1] if i and j else 0

def resistance(i, j):
    return green(i, i) + green(j, j) - green(i, j) - green(j, i)

sums = (resistance(0, 1) + resistance(3, 4),
        resistance(0, 3) + resistance(1, 4),
        resistance(0, 4) + resistance(1, 3))
assert sums == tuple(Fraction(x, 305) for x in (88064, 79872, 79872))
assert sums[0] > sums[1] == sums[2]
assert {4096 * x for row in W for x in row} == {0, 8, 32, 36}
print(f"{len(words)} Haar blocks, {len(cuts)} cuts, 72 grounded inverse checks")
print("scaled conductances: 0 8 32 36")
print("four-point sums:", " ".join(map(str, sums)))
