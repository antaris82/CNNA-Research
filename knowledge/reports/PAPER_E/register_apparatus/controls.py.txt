from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

def check(c, a, b):
    mu = (1 - c*c) / 4
    gain = 2*(c*c + c**6)
    d2 = 1 + c**4
    x, y = c*(a+b), c*(a-b)
    target = [c*c*x, c*c*y, -x, -y]
    u = [F(0)]*4
    t = F(0)
    for k in reversed(range(4)):
        e = target[k]
        u[k], t = c*e - 2*mu*t, 2*e + c*t
    assert t == 0
    assert u == [c*x, 4*mu*x+c*y, -c*x+4*mu*y, -c*y]
    out = []
    for k, z in enumerate(u):
        e, r = c*z + 2*mu*t, -2*z + c*t
        assert e*e + mu*r*r == z*z + mu*t*t
        assert e == c*z - 4*mu*sum(c**(k-1-j)*u[j] for j in range(k))
        out.append(e)
        t = r
    assert out == target and t == 0
    assert sum(z*z for z in u) == d2*(x*x+y*y) == gain*(a*a+b*b)
    writes = [(F(0), F(0))]*2
    for v,w in zip(out[::2], out[1::2]):
        writes.append(((w+v)/2, (w-v)/2))
    assert writes[2:] == [(c**3*a, -c**3*b), (-c*a, c*b)]
    ages = [[], []]
    equal = True
    for n in range(12):
        for i in [0,1]:
            ages[i].insert(0, writes[n][i] if n < 4 else F(0))
            for j, v in enumerate(ages[i]):
                k = n-j
                assert v == ((a,-b)[i]*{2:c**3,3:-c}.get(k,0))
        equal &= ages[0] == ages[1]
        if n >= 3:
            ea,eb = [2*sum(v*v for v in reg) for reg in ages]
            assert (ea,eb) == (gain*a*a, gain*b*b)
            assert (2*ea,2*eb) == (d2*(x+y)**2,d2*(x-y)**2)
    assert equal == (not gain or b == -a)
    assert (ea == eb) == (not gain or a*a == b*b)
    if (c,a,b) == (F(-3,4),1,-1):
        assert u == [0,F(9,8),F(-21,32),F(-9,8)]
        assert out == [0,F(-27,32),0,F(3,2)]
        assert writes[2:] == [(F(-27,64),)*2,(F(3,4),)*2]
        assert ea == eb == F(3033,2048)
    return equal, ea, eb

cs = [F(k,8) for k in range(-8,9)]
xs = [F(k,3) for k in range(-4,5)]
for c,a,b in product(cs,xs,xs):
    check(c,a,b)
for b in (1,-1):
    print("c=-3/4 a=1 b=",b," equal, EA, EB =",check(F(-3,4),F(1),F(b)))
print("PASS",len(cs)*len(xs)**2,"rational cases, 12 rounds each, including c=0 and c=+/-1")
