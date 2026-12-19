from fractions import Fraction

for p in range(2, 4098):
    lam = Fraction(p - 1, p**3)
    raw = Fraction(p - 1, p * (p + 1))
    sq = raw**2 / (lam * (1 - lam))
    simple = Fraction(p * (p - 1), (p + 1)**2)
    assert sq == simple / (1 - lam)
    assert simple - Fraction(2, 9) == Fraction((p - 2) * (7*p + 1), 9 * (p + 1)**2)
    assert Fraction(2, 9) <= simple <= sq <= 1

print("4096 exact rational checks passed (arithmetical read, not primitive-word enumeration).")
