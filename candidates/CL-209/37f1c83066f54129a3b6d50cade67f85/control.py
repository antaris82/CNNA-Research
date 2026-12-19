from fractions import Fraction as F
from math import isqrt
lam=F(4,5**3)
D=16*lam*(1-lam)
assert D==F(88,125)**2

def count(t):
    x=t*t/D
    return isqrt(x.numerator//x.denominator)

checks=0
for i in range(500):
    t=F(i,127)
    counts=[count(t+k) for k in range(177)]
    for j in range(89):
        assert counts[j+88]-counts[j]==125
    increments=[b-a for a,b in zip(counts,counts[1:])]
    assert set(increments)=={1,2}
    assert increments[:88]==increments[88:]
    assert increments[:88].count(2)==37
    checks+=1
print(f'PASS {checks} exact shifted cycles; 88 unit blocks, 125 rounds and 37 two-round blocks per cycle.')
