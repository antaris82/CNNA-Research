from fractions import Fraction as F

checks = 0
for b in range(1, 9):
    q = b + 1
    ratios = {F(0), F(1, q), F(1, q*q), F(2, q), F(1, 2*q)}
    ratios |= {F(i,j) for j in range(1,11) for i in range(11)}
    for r in sorted(ratios):
        x = q*r
        mass = F(0)
        for n in range(13):
            assert (1-x)*mass + b*x**n == b
            checks += 1
            if x < 1:
                a = (1-x)/b
                assert 0 < a and 0 <= a*mass <= 1
                assert a*mass + x**n == 1
                checks += 3
            else:
                assert mass >= b*n
                checks += 1
            if x == 1:
                assert mass == b*n
                checks += 1
            if r == 0 and n > 0:
                assert mass == b
                checks += 1
            mass += b*q**n*r**n
        if x < 1:
            a = (1-x)/b
            assert a*b + q*r == 1
            assert (1-a*b)/q == r
            checks += 2
            for eps in (F(1,2), F(1,5), F(1,10)):
                n = (1/((1-x)*eps)).numerator // (1/((1-x)*eps)).denominator + 1
                assert n*(1-x)*eps > 1
                assert x**n < eps
                checks += 2
    for k in range(7):
        r = F(1,q**(k+1))
        assert (q*r < 1) == (k>0)
        checks += 1
    for n in range(13):
        r = F(1,q*q)
        mass = sum((b*q**j*r**j for j in range(n)),F(0))
        assert F(1,q)*mass + F(1,q**n) == 1
        checks += 1
print(f'PASS: {checks} exact rational checks (finite controls, not proofs)')
