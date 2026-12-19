"""Finite rational checks for CONNECTED.md using expanded ungrouped Haar projections."""
from fractions import Fraction as F
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")


def add(x, t, y):
    z = x.copy()
    for i, v in y.items():
        z[i] = z.get(i, 0) + t * v
        if not z[i]:
            del z[i]
    return z


def span(sites, widths):
    # A branch ending at child c carries its edge at key (c,0).
    # At unaddressed c retain every radial difference from 2 to N.
    N = max(widths)
    weights = {0: F(1), N: F(1, N-1)}
    weights.update({k: F(1, k*(k-1)) for k in range(2, N)})

    def dot(x, y):
        return sum((weights[i[1]]*v*y[i] for i, v in x.items() if i in y), F())

    @lru_cache(None)
    def profile(c, p):
        y = {(c, 0): F(1)}
        if c in sites:
            for i in range(p):
                y = add(y, F(1, p), profile(c+(i,), p))
        else:
            y.update({(c, k): F(1) for k in range(p, N+1)})
        return y

    def child_columns(a, p, m):
        out = []
        for i in range(p):
            c = a+(i,)
            if c in sites:
                out.extend(sector(c, m))
            else:
                out.extend({(c, k): F(1)} for k in range(2, m))
        return out

    @lru_cache(None)
    def sector(a, p):
        out = child_columns(a, p, p)
        z = profile(a+(0,), p)
        for i in range(1, p):
            v = profile(a+(i,), p)
            out.append(add(z, -i, v))
            z = add(z, 1, v)
        return out

    cells = {}
    for a in sites:
        probe = next(i for i in range(min(widths)) if a+(i,) not in sites)
        for i in range(N):
            c = a+(i,)
            special = i if c in sites or i == probe else None
            band = next(k for k in widths if k > i)
            cells.setdefault((a, special, band), []).append(c)
    basis = []
    for group in cells.values():
        pivot = group[0]
        basis.append(((pivot, 0), {(c, 0): F(1) for c in group}))
        if pivot not in sites:
            for k in widths:
                basis.append(((pivot, k), {(c, t): F(1) for c in group for t in range(k, N+1)}))
    assert len(basis) <= len(sites)*(len(widths)+1)*(len(widths)+2)
    total = 0
    for a in sites:
        for p in widths:
            systems = [sector(a, p)] + [child_columns(a, p, m) for m in widths if m >= p]
            for cols in systems:
                for i, x in enumerate(cols):
                    assert dot(x, x) > 0 and not any(dot(x, b) for b in cols[:i])
                for _, x in basis:
                    y = x
                    for b in cols:
                        coeff = dot(x, b)
                        if coeff:
                            y = add(y, -2*coeff/dot(b,b), b)
                    assert dot(x,x) == dot(y,y)
                    for key, col in basis:
                        if key in y:
                            y = add(y, -y[key], col)
                    assert not y, (a, p, y)
                    total += 1
    return total


def gram(steps):
    # A nonnormal rational contraction with unequal singular values 1, 1/2.
    C = ((F(0), F(1)), (F(1, 2), F(0)))

    def entry(i, j):
        if i < j:
            return entry(j, i)
        gap = i//2 - j//2
        if gap % 2:
            return C[i%2][j%2] * F(1, 2)**(gap//2)
        return int(i%2 == j%2) * F(1, 2)**(gap//2)

    n = 2*(steps+1)
    G = [[entry(i, j) for j in range(n)] for i in range(n)]
    for k in range(2):
        for i in reversed(range(2, n)):
            G[i] = [G[i][j] - sum(C[i%2][r]*G[2*(i//2-1)+r][j] for r in range(2)) for j in range(n)]
        G = list(zip(*G))
    for i in range(n):
        for j in range(n):
            expected = (1 if i < 2 else F(3, 4)*(i%2)) if i == j else 0
            assert G[i][j] == expected
    return n*n


if __name__ == '__main__':
    total = sum(span(sites, (3, 5, 6)) for sites in [
        ((), (0,), (1,)), ((), (1,), (1, 0)), ((), (0,), (1,), (0, 1))])
    entries = sum(gram(n) for n in (1, 4, 9))
    print(f'PASS {total} exact multi-site reflection-column checks, {entries} block Gram entries')
