from fractions import Fraction as Q
from itertools import product

def quad(vec, edge, ref):
    return 2 * sum(
        x * y * (ref(j) if i == -1 else edge(i) if j == i + 1 else Q(0))
        for i, x in vec.items() for j, y in vec.items() if i < j
    )

def packet(k, a, b):
    return {-1: Q(1), k: -a, k+1: b, k+2: a}

def alternating(k):
    return Q((-1)**k, 2)

def weak_read(k):
    return Q((-1)**k, k+1)

checks = 0
for j, n, a, b, edge, ref in product(
    range(4), range(1, 21), map(Q, (-2, -1, 0, 1, 2)), (Q(-3, 5), Q(), Q(2, 3)),
    (alternating, weak_read), (weak_read, lambda _: Q(0)),
):
    steps = range(j, j+n)
    ds = [quad(packet(k, a, b), edge, ref)-quad(packet(k, a, -b), edge, ref) for k in steps]
    boundary = 4*a*b*(edge(j+n)-edge(j))
    linear = 4*b*sum(ref(k+1) for k in steps)
    assert sum(ds) == boundary + linear
    bound = 8*abs(a*b)*max(abs(edge(j)), abs(edge(j+n)))
    over = max(Q(0), abs(sum(ds))-bound)
    assert over**2 <= 16*b*b*n*sum(ref(k+1)**2 for k in steps)
    checks += 1

for n in range(2, 34, 2):
    vals = [4*(alternating(k+1)-alternating(k)) for k in range(n)]
    assert sum(vals) == 0 and sum(map(abs, vals)) == 4*n
    checks += 1
print(f"{checks} exact rational checks passed")
