from fractions import Fraction as Q
from itertools import product

checks = 0
for rises in product(range(3), repeat=5):
    xs = [Q(0)]
    for x in rises:
        xs.append(xs[-1] + Q(x, 4))
    b = -(-xs[-1].numerator // xs[-1].denominator)
    for k in range(5):
        e = Q(1, 2**k)
        J = 2**(k+1)*(b+1)
        for H in (lambda i: i+1, lambda i: 2*i+1, lambda i: i-2, lambda i: i+50):
            for s in (0, 3, 10):
                data = lambda j: xs[min(j, len(xs)-1)]
                i = s
                for j in range(J):
                    nxt = max(i,H(i))
                    if data(nxt) < data(i) + e:
                        assert H(i) <= nxt
                        assert max(data(nxt)-data(i),data(i)-data(nxt)) < e
                        assert j < J
                        break
                    i = nxt
                else:
                    raise AssertionError((rises,k,s,J))
                checks += 1
for B in range(128):
    p = lambda n: Q(n > B)
    assert p(B+1)-p(B) == 1
    checks += 1
print(checks, "finite exact budget and delayed-jump checks")
