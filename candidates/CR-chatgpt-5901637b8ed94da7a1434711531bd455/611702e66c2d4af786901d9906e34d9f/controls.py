"""Finite exact comparison, not a proof of the infinite transport limit.

The two rings in the test join each oldest output to the oldest inlet.
Contact index 0 is followed by outputs 1..N and reversed inlets N+1..2N.
Only bank preparations and times through N are compared to outward histories.
A port coordinate denotes beta times its stored rational. The metric therefore
weights ports by beta². No choice of a floating square root is needed.
"""
from fractions import Fraction as Q
from itertools import product

N = 9
L = 2*N + 1
dim = 2 + 2*L
widths = (2, 3, 4, 5, 7, 11, 17, 31, 101)


def check(ok):
    if not ok:
        raise ArithmeticError("exact finite test failed")


def contact(z, order):
    u, w = z[:2]
    arms = [z[2:2+L], z[2+L:]]
    for i in [order, 1-order]:
        x = arms[i][0]
        u, arms[i][0] = a*u - beta2*x, u + a*x
        arms[i] = arms[i][-1:] + arms[i][:-1]
    return [u, w] + arms[0] + arms[1]


def evolve(z, flip):
    v = contact(z, 0)
    # First normal beta W + a X - Y. X and Y are at age one.
    d = v[1] + a*v[3] - v[3+L]
    v[1] -= beta2*d
    v[3] -= a*d
    v[3+L] += d
    if flip:
        # Second normal (1-a) U - (1+a) W.
        e = ((1-a)*v[0] - (1+a)*v[1])/(1+a*a)
        v[0] -= (1-a)*e
        v[1] += (1+a)*e
    return v


def gram(x, y):
    return sum(k*v*w for k, v, w in zip(metric, x, y, strict=True) if v and w)


entries = steps = comparisons = contrasts = 0
for width in widths:
    # r248Arity b = b+2, p3cy_adjacent_lambda_exact, cl104_a_closed,
    # cl104_beta_sq_rational. Width is the coefficient parameter, not a
    # claim that two disjoint ports and a bank fit on a binary star.
    gap = Q(width-1, width**3)
    a = 1 - 8*gap*(1-gap)
    beta2 = 16*gap*(1-gap)*(1-2*gap)**2
    r = a*a
    c, s = 2*a/(1+r), beta2/(1+r)
    check(0 < a < 1 and r + beta2 == 1 and c*c + s*s == 1)
    defect = beta2*(1-a)**2
    check((1-r*r)*(1-c) == defect > 0)
    metric = [1, 1] + [beta2]*(2*L)
    rays = [[Q(1), Q(0)], [c, s]]
    U = rays[0] + [0]*(2*L)
    for flip in (False, True):
        # Check the whole cyclic model, including arbitrary incoming slots.
        cols = [evolve([int(i == j) for j in range(dim)], flip) for i in range(dim)]
        for i, j in product(range(dim), repeat=2):
            check(gram(cols[i], cols[j]) == (metric[i] if i == j else 0))
            entries += 1
        runs = []
        refs = []
        for first in (0, 1):
            order = first
            run = [rays[first] + [0]*(2*L)]
            ref = [U]
            for n in range(1, N+1):
                y = evolve(run[-1], flip)
                old = contact(ref[-1], order)
                order ^= flip
                check(y[2:] == old[2:])
                check(y[2] == y[2+L] == 0)
                check(not any(y[3+N:2+L] + y[3+L+N:]))
                check(y[:2] == [r**n*v for v in rays[order]])
                check(y[0]**2 + y[1]**2 == old[0]**2 == r**(2*n))
                check((y[0] == old[0]) == (order == 0))
                check(gram(y, y) == gram(old, old) == 1)
                run.append(y)
                ref.append(old)
                steps += 1
            runs.append(run)
            refs.append(ref)
        # Compare all times within and across preparations.
        for i, j, m, n in product(range(2), range(2), range(N), range(N)):
            x, y = runs[i], runs[j]
            u, v = refs[i], refs[j]
            check(gram(x[m], y[n]) == gram(x[m+1], y[n+1]))
            switched = (i ^ (m*flip % 2)) != (j ^ (n*flip % 2))
            loss = gram(u[m], v[n]) - gram(u[m+1], v[n+1])
            check(loss == (defect*r**(m+n) if switched else 0))
            comparisons += 1
            contrasts += switched

print(f"PASS {len(widths)} widths, {dim} coordinates, {entries} cyclic Gram entries, "
      f"{steps} history steps, {comparisons} pairing comparisons, {contrasts} nonzero defects.")
