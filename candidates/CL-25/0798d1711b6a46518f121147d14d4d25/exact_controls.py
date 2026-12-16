from fractions import Fraction
from itertools import product

enumerations = 0
for m in range(2, 6):
    for q in range(1, m + 1):
        for n in range(5):
            support = set(product(range(q), repeat=n))
            total = Fraction()
            nonzero = 0
            for u in product(range(m), repeat=n):
                for v in product(range(m), repeat=n):
                    if u == v and u in support:
                        nonzero += 1
                        total += Fraction(1, q**n)
            assert nonzero == q**n and total == 1
            assert total * Fraction(1, m**n) == Fraction(1, m**n)
            enumerations += 1

finite = 0
for m in range(2, 81):
    b = Fraction(1, m)
    limit = (1 - b) / (1 + b)
    prev = Fraction(1)
    for n in range(1, 41):
        weights = sum(b**i for i in range(n))
        defect = (1 - b) * sum(b ** (2*i) for i in range(n))
        bound = defect / weights + b**n
        assert bound == limit + 2 * b**n / (1 + b)
        assert limit < bound <= prev <= 1
        prev = bound
        finite += 1
print(f"{enumerations} finite word-pair enumerations; {finite} exact finite-cutoff controls.")
print("These check arithmetic, not existence of a compatible joint state or flow.")
