from fractions import Fraction as R
from controls import Q, coerce, floor, zero, one, clamp, fraction
import itertools
def lit(k,g,m,v):
    x = fraction(g*v)
    for _ in range(m):
        if x == one: return False
        x = 1-(1-x)*(1-clamp(k*x))**2
    return x<one
checks=0
for k,g,m in itertools.product((coerce(R(3,2)),coerce(2),Q(R(2),-R(1,10))), (coerce(1),coerce(2),Q(R(1),R(1,10))), range(4)):
    lo,hi=R(0),R(1)
    for n in range(12):
        assert lit(k,g,m,coerce(lo)) and not lit(k,g,m,coerce(hi))
        assert hi-lo == R(1,2**n)
        assert one <= 2*((1+2*k)**m)*g*hi
        assert (k-1)*((1+2*k)**m)*lo < 1+2*k
        checks+=4
        mid=(lo+hi)/2
        if lit(k,g,m,coerce(mid)): lo=mid
        else: hi=mid
# The chord gap identity and rational estimates, not numerical angles.
pts=[((1-t*t)/(1+t*t), abs(2*t/(1+t*t))) for t in (R(i,8) for i in range(-16,17))]
for (a,c),(b,d) in itertools.product(pts,repeat=2):
    e=abs(a-b)
    assert (a-b)**2+(c-d)**2==2*(1-a*b-c*d)
    assert abs((c-d)*(c+d))==abs((a-b)*(a+b))
    assert (c-d)**2 <= 2*e
    assert (a-b)**2+(c-d)**2 <= 4*e
    checks+=4
print(f'PASS {checks} exact additional bisection, geometric-cutoff bracket and chord-gap controls. No angle approximations or empirical frequency fit are used as proofs.')
