from fractions import Fraction as F
from math import gcd


def outputs(t, length):
    a=F(125,88)*t
    def ticks(k):
        return (a+F(125*k,88)).__floor__()
    return tuple(ticks(n+1)-ticks(n) for n in range(length))


periods=windows=0
for i in range(250):
    t=F(i,127)
    values=outputs(t,3*88)
    assert sum(values[:88])==125
    for p in range(1,2*88+1):
        assert (values[p:p+88]==values[:88])==(p%88==0)
        periods+=1
    assert len({values[n:n+88] for n in range(88)})==88
    windows+=88
assert gcd(88,125)==1 and 88*27-125*19==1
print(f'PASS {periods} exact period tests; {windows} distinct within-cycle futures across rational start offsets.')
