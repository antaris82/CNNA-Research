from fractions import Fraction as F
from itertools import combinations
from random import Random


def matvec(mat, vec):
    return [sum(a*b for a, b in zip(row, vec)) for row in mat]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


rng = Random(99)
windows = cases = proper_nonzero = full_gauge = empty = 0
for p in range(2, 10):
    for r in range(p+1):
        for marks in combinations(range(p), r):
            windows += 1
            g = [[F(p*(i == j)-1, p-1) for j in marks] for i in marks]
            m = [[F(p-1, p**3)*a for a in row] for row in g]
            for a, i in enumerate(marks):
                for b, j in enumerate(marks):
                    assert p*((i == j)-p*p*m[a][b]) == 1
            base = [[F(int(i == j)) for j in marks] for i in marks]
            contrasts = [[a-b for a, b in zip(base[0], e)] for e in base[1:]]
            extras = [[F(rng.randrange(-3,4), rng.randrange(1,5)) for _ in marks] for _ in range(3)]
            for f in [[F(0)]*r, [F(1)]*r] + base + contrasts + extras:
                cases += 1
                residual = [p*(a-p*p*b) for a, b in zip(f, matvec(m, f))]
                assert residual == [sum(f)]*r
                assert [sum(residual)]*r == [r*a for a in residual]
                energy = dot(residual, matvec(g, residual))
                assert energy == F(r*(p-r), p-1)*sum(f)**2
                if 0 < r < p:
                    assert (energy == 0) == (sum(f) == 0)
                    assert (dot(f, matvec(g, f)) == 0) == all(a == 0 for a in f)
                    if sum(f) != 0:
                        proper_nonzero += 1
                        assert sum(a != 0 for a in residual) == r
                elif r == p:
                    full_gauge += 1
                    assert energy == 0
                    assert (dot(f, matvec(g, f)) == 0) == all(a == f[0] for a in f)
                else:
                    empty += 1
                    assert residual == [] and energy == 0

print(f"{windows} marked lists; {cases} exact rational vectors.")
print(f"{proper_nonzero} proper nonzero residuals; {full_gauge} full-chart controls; {empty} empty-chart controls.")
