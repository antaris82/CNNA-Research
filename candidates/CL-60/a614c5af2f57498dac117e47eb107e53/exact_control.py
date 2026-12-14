from fractions import Fraction as Q
from itertools import product

n = 0
for b in range(1, 6):
    for m in range(b, b + 7):
        for x in product(range(-2, 3), repeat=b):
            s = sum(x)
            w = [Q(s, m)] * m
            d = [v - z for v, z in zip(w, [Q(s, b)] * b + [0] * (m - b))]
            ss = sum(z * z for z in d)
            assert ss == s * s * (Q(1, b) - Q(1, m))
            assert ss <= (1 - Q(b, m)) * sum(z * z for z in x)
            assert (not any(d)) == (m == b or s == 0)
            assert sum(z - v for z, v in zip(list(x) + [0] * (m - b), w)) == 0
            assert sum(z * z for z in w) == Q(s * s, m)
            assert sum(abs(z) for z in w) == abs(s)
            n += 1
print(n, "exact rational projection, kernel, bound and correction cases")
