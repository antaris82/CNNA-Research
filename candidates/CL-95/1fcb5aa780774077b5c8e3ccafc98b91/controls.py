from fractions import Fraction as Q
from math import asin, floor, sqrt


count = 0
for p in range(2, 33):
    for r in range(1, p + 1):
        col, contrast = Q(p - r, p**3), Q(1, p**2)
        assert Q(1, p**2) - r * Q(1, p**3) == col
        assert Q(0) <= col < contrast < 1
        assert (col == 0) == (p == r)
        for j in range(p + 1):
            factor = 1
            for i in range(r):
                factor *= 2 * int(i == j) - 1
            assert factor == (-1)**r * (1 - 2 * int(j < r))
            count += 1
print(f"{count} exact diagonal word-parity and spectrum controls")

for r in (2, 3, 5, 11):
    p = 10**5 + r + 2
    gap = 2 * (asin(1 / p) - asin(sqrt(1 - r / p) / p))
    assert abs(p * p * gap - r) < 0.001
    assert abs(floor(0.7 * p * p) * gap - 0.7 * r) < 0.001

for rho in (0.25, 0.5, 0.75):
    p = 10**5
    r = floor(rho * p)
    gap = 2 * (asin(1 / p) - asin(sqrt(1 - r / p) / p))
    assert abs(p * gap - 2 * (1 - sqrt(1 - rho))) < 1e-8
print("7 floating-point convergence diagnostics (not proof)")
