from fractions import Fraction
from functools import cache
from itertools import product


def compositions(s, q):
    if q == 1:
        yield (s,)
    else:
        for i in range(s + 1):
            for tail in compositions(s - i, q - 1):
                yield (i, *tail)


@cache
def collisions(q, s):
    if s == 0:
        return {Fraction(1)}
    return {
        sum(x) / (q * q)
        for t in compositions(s - 1, q)
        for x in product(*(collisions(q, k) for k in t))
    }


comparisons = budgets = 0
for q in range(2, 6):
    for s in range(13):
        h, r = 0, s
        while r >= q**h:
            r -= q**h
            h += 1
        exact = Fraction(1, q**h) - Fraction(r * (q - 1), q ** (2 * h + 1))
        attainable = collisions(q, s)
        assert exact in attainable and all(x >= exact for x in attainable)
        assert ((q**h - r) * Fraction(1, q ** (2 * h))
                + q * r * Fraction(1, q ** (2 * h + 2))) == exact
        budgets += 1
        comparisons += len(attainable)
print(f"{budgets} arity/budget pairs; {comparisons} distinct attainable rational collisions checked")
