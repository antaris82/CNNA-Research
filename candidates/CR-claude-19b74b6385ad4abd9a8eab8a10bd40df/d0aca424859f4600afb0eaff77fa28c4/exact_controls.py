from fractions import Fraction as Q


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def rank(rows):
    a = [list(r) for r in rows]
    n = 0
    for j in range(len(a[0])):
        k = next((k for k in range(n, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[n], a[k] = a[k], a[n]
        r = a[n][j]
        a[n] = [x / r for x in a[n]]
        for k in range(n + 1, len(a)):
            q = a[k][j]
            a[k] = [x - q * y for x, y in zip(a[k], a[n], strict=True)]
        n += 1
    return n


pair, dims = 0, 0
for q in range(2, 25):
    heads = [tuple(Q(1) if i == j else -Q(1, q - 1) for j in range(q))
             for i in range(q)]
    assert all(sum(x) == 0 for x in heads)
    metric = Q(q - 1, q)
    for pivot in range(q):
        ix = [k for k in range(q) if k != pivot]
        deltas = [tuple(x - y for x, y in zip(heads[i], heads[pivot], strict=True)) for i in ix]
        assert rank(deltas) == q - 1
        for i, d in zip(ix, deltas, strict=True):
            for j in ix:
                assert metric * dot(d, heads[j]) == (Q(q, q - 1) if i == j else 0)
                pair += 1
    for depth in range(11):
        r = sum(q ** k * (q - 1) for k in range(depth))
        assert r == q ** depth - 1
        if depth:
            assert r % 2 == (q + 1) % 2
        dims += 1

print(f"{pair} exact dual Gram entries, {dims} exact finite-frontier dimension checks")
print("Controls check finite arithmetic only; actual cut identities and nonmembership are Lean theorems.")
