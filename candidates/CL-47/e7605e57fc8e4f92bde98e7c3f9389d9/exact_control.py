from fractions import Fraction as Q
from itertools import product


def rank(rows, d):
    a = [list(map(Q, row)) for row in rows]
    r = 0
    for j in range(d):
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        a[r] = [v / a[r][j] for v in a[r]]
        for i in range(r + 1, len(a)):
            t = a[i][j]
            a[i] = [x - t * y for x, y in zip(a[i], a[r])]
        r += 1
    return r


ranks = 0
for d in range(1, 4):
    rows = list(product(range(-1, 2), repeat=d))
    for k in range(3):
        for probes in product(rows, repeat=k):
            observations = [
                [sum(weights[i] * probes[i][j] for i in range(k)) for j in range(d)]
                for weights in product((-1, 1), repeat=k)
            ]
            assert rank(observations, d) <= rank(probes, d) <= k
            ranks += 1

radii = 0
for a, b in [(1, 0), (0, 1), (Q(3, 5), Q(4, 5)), (Q(5, 13), -Q(12, 13))]:
    assert a*a + b*b == 1
    for u, v in product([Q(i, 5) for i in range(-10, 11)], repeat=2):
        ep, en = (a-u)**2 + (b-v)**2, (-a-u)**2 + (-b-v)**2
        assert ep + en == 2*(1+u*u+v*v)
        assert max(ep, en) >= 1
        radii += 1
print(f"{ranks} exact rank fixtures; {radii} rational antipodal radius fixtures; PASS")
