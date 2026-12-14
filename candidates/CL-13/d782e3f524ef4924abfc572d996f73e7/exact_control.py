from fractions import Fraction as F
from itertools import product


def drain(r, xs):
    n = 0
    for x in xs:
        current = r + x
        k = current.numerator // current.denominator
        n += k
        r = current - k
    return n, r


grid = [F(i, 8) for i in range(13)]
steps = [(x, q, abs(x - q)) for x, q in product(grid, repeat=2)
         if abs(x - q) <= F(1, 4)]
checked = safe = 0
for length in range(3):
    for entries in product(steps, repeat=length):
        a = sum(x for x, q, e in entries)
        qs = [q for x, q, e in entries]
        e = sum(e for x, q, e in entries)
        for r in (F(0), F(1, 8), F(1, 2), F(7, 8), F(99, 100)):
            n, u = drain(r, qs)
            t = r + a
            assert 0 <= u < 1 and n + u == r + sum(qs)
            assert abs(n - a) < 1 + e
            checked += 1
            m = t.numerator // t.denominator
            if m <= t - e and t + e < m + 1:
                assert n == m
                safe += 1

for k in range(129):
    e = F(1, 2**k)
    assert drain(F(0), [1 - e]) == (0, 1 - e)
    assert drain(F(0), [F(1)]) == (1, 0)
print(f"{checked} finite trains, {safe} safe-bin checks, 129 boundary pairs")
