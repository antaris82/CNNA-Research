from fractions import Fraction
from itertools import product

eps = lambda n: Fraction(1, 2 ** n)
checked = 0
for n in range(13):
    for bits in product((False, True), repeat=n + 2):
        hit = next((i for i, t in enumerate(bits) if t), None)
        x = Fraction(0) if hit is None else eps(hit)
        rank = (1, x)
        tie_gap = (1, 1 - x)
        assert 0 <= x <= 1
        assert (rank[1] == 0) == (hit is None)
        assert tie_gap[0] - tie_gap[1] == x
        assert (x*x > 0) == (x > 0)
        prefix_hit = next((i for i, t in enumerate(bits[:n + 1]) if t), None)
        if prefix_hit is None:
            assert x <= eps(n + 1)
            assert x*x <= eps(n + 1)**2
        if x*x >= eps(n)**2:
            assert prefix_hit is not None and x*x == eps(prefix_hit)**2
        if x >= eps(n):
            assert prefix_hit is not None and x == eps(prefix_hit)
        checked += 1
for n in range(65):
    assert eps(n + 1) < eps(n)
    assert not any(([False] * (n + 1) + [True])[:n + 1])
    checked += 1
print(f"{checked} exact rational cases passed")
