from fractions import Fraction as Q

tested = 0
for k in range(-32, 33):
    t = Q(k, 13)
    a, b = (1 - t*t)/(1 + t*t), 2*t/(1 + t*t)
    assert a*a+b*b == 1
    rate = a*a+2*b*b
    ra, rb = a-rate*a, 2*b-rate*b
    assert (ra, rb) == (-a*b*b, a*a*b)
    assert a*ra+b*rb == 0
    assert ra*ra+rb*rb == a*a*b*b
    for j in range(65):
        r = Q(j, 64)
        n = a*a+r*r*b*b
        if n == 0:
            continue
        u2, v2 = a*a/n, r*r*b*b/n
        assert u2+v2 == 1
        assert rate-(u2+2*v2) == a*a*b*b*(1-r*r)/n
        assert a*a*v2 <= r*r*b*b
        if a*b and r < 1:
            assert u2+2*v2 < rate
        tested += 1
assert (1-3, 2-3) != (0,0)
assert ((1**2+2*0**2),(0**2+2*1**2)) == (1,2)
print(f"{tested} exact rational cases passed")
