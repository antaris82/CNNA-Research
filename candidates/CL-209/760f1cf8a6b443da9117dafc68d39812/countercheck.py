from fractions import Fraction as Q
from math import isqrt
from random import Random


def arity(P, e):
    x = P / e
    return -(-x.numerator // x.denominator)


r = Random(209)
for _ in range(8192):
    e = Q(r.randrange(1, 200), r.randrange(1, 60))
    P = e + Q(r.randrange(1, 200), r.randrange(1, 60))
    k = arity(P, e)
    actual = P / k
    assert k >= 2
    assert k - 1 < P / e <= k
    assert actual <= e < P / (k - 1)
    assert 0 <= e - actual <= e*e/P
    assert P / (k + 1) <= actual
print("Positive rational arity rounds and neighboring controls: 8192")
formed = 0
for n in range(2, 98):
    lim = isqrt(n**7)
    for j in (1, 2, lim//7, lim//2, max(1,lim-1), lim):
        e = Q(j, n**3)
        k = arity(Q(n*n), e)
        assert e*e <= n and k*k >= n**3
        assert Q(0) <= e-Q(n*n, k) <= Q(1,n)
        formed += 1
print(f"Growing-window count samples: {formed}")
assert arity(Q(12), Q(3,2)) == 8
assert Q(12, 8) == Q(3,2)
assert arity(Q(9), Q(8)) == 2
assert Q(9,2) < Q(8) < Q(9)
print("Boundary controls: exact divisibility and arity-one predecessor excluded.")
