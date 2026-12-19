from fractions import Fraction as Q
from math import isqrt

count = 0
for p in range(2, 130):
    lam = Q(p-1, p**3)
    d2 = 16*lam*(1-lam)
    old = -1
    for a in range(129):
        t = Q(a,37)
        x = t*t/d2
        n = isqrt(x.numerator//x.denominator)
        assert n >= old
        assert n*n*d2 <= t*t < (n+1)*(n+1)*d2
        old = n
        count += 1
for n in range(1,129):
    for x,k in ((Q(n*n), n),(Q(n*n)-Q(1,19),n-1)):
        assert isqrt(x.numerator//x.denominator) == k
print(f'{count} exact rational clock samples; 256 threshold-side controls.')
