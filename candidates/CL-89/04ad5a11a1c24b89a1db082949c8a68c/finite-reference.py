from fractions import Fraction as F
from itertools import product

scalars = 0
for q in range(2, 33):
    r = F(1, q)
    fixed = F(q - 1, q + 1)
    for t in (F(0), F(1, 13), F(1, 2), F(12, 13), F(1)):
        p = t
        for n in range(32):
            assert p == fixed + r ** (2*n) * (t - fixed)
            p = r*r*p + (1-r)**2
            scalars += 1
words = 0
for q in range(2, 5):
    L = range(q)
    r = F(1,q)
    def shift_avg(f, w):
        return r * sum(f((i,) + w) for i in L)
    for n in range(3):
        for i in L:
            f = lambda w: F(w[n] == i)
            XX = f
            for _ in range(n):
                base = XX
                XX = lambda w, base=base: shift_avg(base, w)
            vals = []
            for w in product(L, repeat=n+1):
                assert XX(w) == F(w[0] == i)
                vals.append(abs(XX(w)-r))
                words += 1
            assert max(vals) == 1-r
print(f"Exact scalar recurrence checks: {scalars}")
print(f"Exact diagonal cylinder checks: {words}")
print("Finite reference controls only; they do not prove the infinite-space or source-binding assertions.")
