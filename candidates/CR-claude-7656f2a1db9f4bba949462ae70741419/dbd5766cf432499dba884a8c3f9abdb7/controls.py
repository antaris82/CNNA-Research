from fractions import Fraction as F

for p in range(2, 513):
    lam = F(p-1, p**3)
    a = 1 - 8*lam*(1-lam)
    beta2 = 16*lam*(1-lam)*(1-2*lam)**2
    assert a*a + beta2 == 1
    assert beta2 > 0
    x, y = F(1), F(0)
    for n in range(1, 13):
        x, y = a*x - beta2*y, x + a*y
        assert x*x + beta2*y*y == 1
        if n == 1:
            assert x == a
        if n == 2:
            assert a**n - x == beta2
print("511 arities, 6132 exact rational orbit steps.")
