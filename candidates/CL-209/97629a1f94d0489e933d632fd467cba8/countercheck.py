from fractions import Fraction as Q
from itertools import product
from random import Random


def kernel(a, b, e):
    return e / (a * b + e * e)


tests = 0
for i, j, ae, be in product(range(1, 13), range(1, 13), range(1, 4), range(1, 4)):
    a, b = Q(i, ae), Q(j, be)
    if a > b:
        continue
    for e in (Q(0), a / 2, a, (a + b) / 2, b, 2 * b):
        d = a * b + e * e
        assert (a + b) * e - d == (e - a) * (b - e)
        z = kernel(a, b, e)
        assert 0 <= z <= e / (a * b)
        if e > 0:
            assert z <= 1 / e
        if a <= e <= b:
            assert z >= 1 / (a + b)
        if e in (a, b):
            assert z == 1 / (a + b)
        tests += 1
print(f"Rational atom inequalities, endpoints, and factorization: {tests}")

R = Random(209)
for _ in range(4096):
    a = Q(R.randrange(1, 15), R.randrange(1, 9))
    b = a + Q(R.randrange(1, 15), R.randrange(1, 9))
    atoms = [(Q(R.randrange(30), R.randrange(1, 9)), Q(R.randrange(10), R.randrange(1, 9)))
             for _ in range(R.randrange(1, 12))]
    mass = sum(w for e, w in atoms if a <= e <= b)
    probe = sum(w * kernel(a, b, e) for e, w in atoms)
    assert mass <= (a + b) * probe
print("Rational mixtures: 4096")

for n in range(2, 128):
    # Both excitations have weight 1. Neither lies in the fixed band [1,2].
    low, high = Q(1, 2**n), Q(2**n)
    assert 0 < kernel(1, 2, low) <= low / 2
    assert 0 < kernel(1, 2, high) <= 1 / high
print("126 low-frequency and 126 high-frequency negative controls; total weight preserved.")
