from fractions import Fraction

cases = zeros = 0
for s in sorted({Fraction(p, q) for p in range(1, 37) for q in range(1, 37)}):
    a = (1 - s) / (1 + s)
    period = {Fraction(1, 3): 3, Fraction(1): 2, Fraction(3): 3}.get(s)
    prev, curr = Fraction(0), Fraction(1)
    for n in range(1, 81):
        assert (curr == 0) == (period is not None and n % period == 0), (s, n)
        cases += 1
        zeros += curr == 0
        prev, curr = curr, 2 * a * curr - prev
print(f"{cases} exact rational continuant checks; {zeros} expected zeros")
