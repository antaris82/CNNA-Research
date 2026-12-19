from fractions import Fraction as F
from math import isqrt


def mul(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))


I = ((F(1), F(0)), (F(0), F(1)))


def power(a, n):
    acc = I
    while n:
        if n & 1:
            acc = mul(acc, a)
        a = mul(a, a)
        n //= 2
    return acc


def count(x, d2):
    y = x*x/d2
    return isqrt(y.numerator//y.denominator)


arith = words = energy = 0
for q in range(2, 19):
    l = F(q-1, q**3)
    g = l*(1-l)
    d2 = 16*g
    a = 2*l-1
    step = mul(((a, -2*g), (F(2), a)), ((a, -2*g), (F(2), a)))
    times = [F(i, 17) for i in range(36)]
    steps = {t: count(t, d2) for t in times}
    powers = [power(step, n) for n in range(2*max(steps.values())+3)]
    def error(left, right, x, y):
        dx, dy = (sum((left[i][j]-right[i][j]) * v
                      for j, v in enumerate((x,y))) for i in range(2))
        return dx*dx+g*dy*dy
    for t in times:
        for u in times:
            m = steps[t]+steps[u]
            k = count(t+u,d2)
            assert m <= k <= m+1
            assert (k == m+1) == ((m+1)**2*d2 <= (t+u)**2)
            arith += 1
            composed = mul(powers[steps[u]], powers[steps[t]])
            assert powers[k] == (composed if k==m else mul(step,composed))
            words += 1
            for x,y in ((1,0),(0,1),(2,-3)):
                assert error(powers[k],composed,x,y) == (
                    0 if k==m else error(step,I,x,y))
                energy += 1
assert (count(F(1),F(7,4)),count(F(2),F(7,4))) == (0,1)
assert (count(F(1,2),F(7,4)),count(F(1),F(7,4))) == (0,0)
assert ((F(2)**2)*(F(9,4))) == F(3)**2 and count(F(3),F(9,4)) == 2
print(f'PASS {arith} square carry decisions; {words} actual plane matrices; {energy} exact energies.')
print('Binary reference: intervals (1,1) carry and (1/2,1/2) do not. Grid equality included.')
