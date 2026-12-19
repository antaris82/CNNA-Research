from fractions import Fraction as Q
from itertools import product

coeffs = [Q(i, 3) for i in range(-4, 5)]
mixes = signed = history = balance = 0
for P in range(3, 18):
    lam = Q(P-1, P**3)
    a = 1 - 8*lam*(1-lam)
    a2, v2 = a*a, 1-a*a
    assert 0 < a2 < 1 and 0 < v2 < 1
    for p, h in product([Q(i, 8) for i in range(9)], repeat=2):
        value = p
        for n in range(1, 10):
            value = a2*value+v2*h
            assert value-h == a2**n*(p-h)
            history += 1
        assert (a2*p+v2*h == p) == (p == h)
        mixes += 1
for (a, v), x, y in product([(Q(3,5), Q(4,5)),(Q(5,13),Q(12,13))],coeffs,coeffs):
    minus, plus = (a*x-v*y)**2, (a*x+v*y)**2
    assert (minus+plus)/2 == a*a*x*x+v*v*y*y
    assert plus-minus == 4*a*v*x*y
    signed += 1
for down, q, p, j in product([Q(1,2),Q(3,4)], [Q(i,9) for i in range(9)], coeffs, range(1,8)):
    c, d = q**j*p, q**(j+1)*p
    assert (down*q)*c == down*d
    assert (down*q)*c != down*(d+Q(1,17))
    balance += 1
print(f'{mixes} fixed-weight controls; {history} iterated-step controls; {signed} coherent sign controls; {balance} adjacent balance controls')
