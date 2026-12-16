from fractions import Fraction as Q
from itertools import product


def step(p, f):
    return [v - sum(f)/p for v in f]


def energy(p, f):
    return (p*sum(x*x for x in f) - sum(f)**2)/(p-1)


cases = 0
for p in range(2, 13):
    for r in range(1, p):
        vectors = ([Q(1)]*r, [Q(1)]+[Q(0)]*(r-1),
                   [Q((-1)**i*(i+1), 3) for i in range(r)])
        for f, n in product(vectors, (0, 1, 2, 4, 7)):
            m = sum(f)/r
            g = [x-m for x in f]
            lam = 1-Q(r,p)
            x = f
            for _ in range(n):
                x = step(p, x)
            assert x == [v+lam**n*m for v in g]
            assert energy(p, x) == (p*sum(v*v for v in g) +
                                    r*(p-r)*(m*lam**n)**2)/(p-1)
            assert sum(x) == (lam**n)*sum(f)
            cases += 1
print(f"actual_chart_coefficient_powers_and_energy={cases}")

for p in range(3, 30):
    a, b = [Q(1), Q(-1)], [Q(0), Q(0)]
    assert sum(a) == sum(b) == 0
    assert step(p, a) == a and energy(p, a) > energy(p, b)
    x = step(p, [Q(1),Q(1)])
    assert x[0] == x[1] > 0
print("two_sibling_symmetry_hidden_energy=27")
