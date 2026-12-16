from fractions import Fraction as F
from random import Random

rng = Random(105)
n_scan = n_deficit = 0


def first_above(entries, threshold, order):
    return next((i for i in order if entries[i] > threshold), None)


def dyadic_below(bound):
    eps = F(1)
    while eps >= bound:
        eps /= 2
    return eps


for n in range(1, 25):
    for j in range(n):
        for b in (F(1, 17), F(19, 53), F(1), F(11, 3)):
            order = list(range(n))
            rng.shuffle(order)
            eps = dyadic_below(b / (3*n+1))
            for total in (b, b + F(7, 23)):
                weights = [F(0)] * n
                weights[j] = total
                perturb = [rng.choice((-eps, F(0), eps)) for _ in range(n)]
                perturb[j] = -eps
                estimates = [x+y for x, y in zip(weights, perturb)]
                for order_ in (order, list(reversed(order))):
                    item = first_above(estimates, 2*eps, order_)
                    assert item == j and weights[item] > eps
                    assert sum(weights) >= b
                    assert all(weights[i] == 0 for i in range(n) if i != item)
                    n_scan += 1

for p in range(2, 129):
    diag = F(p-1, p)
    off = F(1, p*(p-1))
    half = F(1, 2)
    margin = half - F(1, p)
    assert margin == F(p-2, 2*p)
    assert diag + (p-1)*off == 1
    assert (2*p)*margin == p-2
    for j in range(p):
        values = [off] * p
        values[j] = diag
        if p == 2:
            assert values == [half, half]
            assert first_above(values, half, range(p)) is None
        else:
            eps = margin*F(999, 1000)
            trial = [x+eps for x in values]
            trial[j] = diag-eps
            assert first_above(trial, half, range(p)) == j
            sharp = list(values)
            sharp[j] = half
            assert max(abs(x-y) for x, y in zip(sharp, values)) == margin
            assert first_above(sharp, half, range(p)) is None
        n_deficit += 1

print(f"{n_scan} exact positive-budget scans; {n_deficit} deficit-column controls, including boundary ties.")

from itertools import product

states = 0
for p in range(2, 8):
    for coefficients in product((-1, 0, 1), repeat=p):
        center = F(sum(coefficients), p)
        reads = [F(a) - center for a in coefficients]
        weights = [F(p-1, p)*a*a for a in reads]
        assert sum(reads) == 0
        nonzero = [i for i, w in enumerate(weights) if w != 0]
        assert len(nonzero) != 1
        assert (len(nonzero) <= 1) == all(w == 0 for w in weights)
        assert all((a == 0) == (w == 0) for a, w in zip(reads, weights))
        states += 1
print(f"{states} exact centered read-vector controls, including constant preparations.")
