from fractions import Fraction

for n in range(10_001):
    assert Fraction(n + 2, n + 3) == 1 - Fraction(1, n + 3)
    assert Fraction(n + 2, (2*n + 2) + 2) == Fraction(1, 2)
print("20,002 exact rational checks passed (adjacent and doubled reindexing).")
