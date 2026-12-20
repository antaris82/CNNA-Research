from fractions import Fraction as Q
from itertools import product

scalars = (Q(-3, 2), Q(-1, 3), Q(0), Q(2, 5), Q(3, 2))
words = [w for k in range(6) for w in product((False, True), repeat=k)]
cases = prefixes = 0
for n, m, u, v in product(range(1, 5), range(1, 5), scalars, scalars):
    left = [u + Q(2 * j + 1 - n, 3) for j in range(n)]
    right = [v + Q(2 * j + 1 - m, 5) for j in range(m)]
    assert sum(left) == n * u and sum(right) == m * v
    side_min = sum((a-u)**2 for a in left) + sum((a-v)**2 for a in right)
    def energy(x, y):
        return sum((x-a)**2 for a in left) + sum((y-a)**2 for a in right) + (x-y)**2
    r = 1 + Q(1, n) + Q(1, m)
    cur = (u-v) / r
    X, Y = u - cur/n, v + cur/m
    assert energy(X, Y) - side_min == (u-v)**2/r
    assert ((energy(X,Y) > side_min) == (u != v))
    for w in words:
        x, y = u, v
        all_strict = all_greedy = True
        for b in w:
            xl, yr = (y+n*u)/(1+n), (x+m*v)/(1+m)
            dl, dr = (1+n)*(x-xl)**2, (1+m)*(y-yr)**2
            assert energy(x,y)-energy(xl,y) == dl
            assert energy(x,y)-energy(x,yr) == dr
            all_greedy &= (dl <= dr if b else dr <= dl)
            all_strict &= (dr > 0 if b else dl > 0)
            x, y = (x,yr) if b else (xl,y)
            assert energy(X,Y) <= energy(x,y)
        alternates = all(a != b for a,b in zip(w, w[1:]))
        if u == v:
            assert (x,y) == (u,v) and all_greedy and all_strict == (not w)
        else:
            assert x != X and y != Y
            assert all_strict == alternates
            right_first = bool(w and w[0])
            first_admitted = not w or (m <= n if right_first else n <= m)
            assert all_greedy == (first_admitted and alternates)
        prefixes += 1
    cases += 1
print(f"RATIONAL_CONTROL_PASS {cases} fixed trace fixtures; {prefixes} schedule prefixes; exact gaps, separate gains and both schedule criteria")
