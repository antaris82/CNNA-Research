from fractions import Fraction as Q
from itertools import product

checked = 0
for j in range(1, 120):
    u = Q(j, 120)
    a, b = (1-u*u)/(1+u*u), 2*u/(1+u*u)
    assert a*a+b*b == 1
    if a < b:
        a, b = b, a
    for i in range(1, 33):
        hD = Q(i, 64)
        k = hD*(a*a-b*b)*a*b/2
        z = 1/(1+k*k)
        c, s = (1-k*k)*z, 2*k*z
        aa, bb = c*a+s*b, c*b-s*a
        assert aa*aa+bb*bb == 1
        assert aa-a == z*(k+k)*(b-k*a)
        assert b-bb == z*(2*k*a+2*k*k*b)
        if a > b:
            assert a < aa and 0 < bb < b
        checked += 1
for w, d, Delta in product((Q(i, 20) for i in range(21)), (Q(0), Q(1), Q(3)), (Q(-2), Q(0), Q(2))):
    slope = 2*Delta+d*(1-2*w)
    drift = -2*w*(1-w)*slope
    assert (slope/2)*drift == -w*(1-w)*slope*slope
    checked += 1
drift = lambda w: 2*w*(1-w)*(2*w-1)
assert (drift(0)+drift(1))/2 == 0
assert (drift(Q(1, 4))*2+drift(1))/3 == -Q(1, 8)
print(f"{checked+2} exact rational cases passed")
