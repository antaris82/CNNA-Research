#!/usr/bin/env python3
"""A local dose sequence causing five simultaneous completions. All tests are rational."""
from fractions import Fraction as Q


def require(condition):
    if not condition:
        raise ArithmeticError('unexpected dose or lamp')


def schedule(n, g, kappa, h):
    y = [Q(1, 2)]
    lamp = Q(0)
    for j in range(1, n+1):
        y.append(1+(j-1)*lamp+h/g)
        lamp = h*(2-h)
        require(0 < kappa*lamp < 1)
        h += (1-h)*kappa*lamp
    return y


def check():
    n, g, kappa = 5, Q(2), Q(2)
    eps = Q(1, 100)
    drive = schedule(n, g, kappa, Q(1, 2**18))
    require(drive[-1] < 1+eps)
    cells = []
    prev = Q(0)
    print('tick cumulative_dose active_cells completions')
    for t in range(15):
        w = drive[min(t, n)]
        require(0 <= w-prev <= 1)
        prev = w
        raw = g*(w-sum(cells)-1)
        require((0 < raw < 1) if 1 <= t <= n else raw < 0)
        z = min(Q(1), max(Q(0), raw))
        require(all(kappa*x != 1 for x in cells))
        new = [x+(1-x)*min(1, kappa*x)*(2-min(1, kappa*x)) for x in cells]
        new.append(z*(2-z))
        done = new.count(1)-cells.count(1)
        cells = new
        active = [x for x in cells if x > 0]
        require(len(active) == min(t, n) and len(set(active)) <= 1)
        print(t, f'{float(w):.9f}', len(active), done)
        if done:
            require(t > n and done == n and sum(cells) == n)
            return
    raise ArithmeticError('no burst observed')


if __name__ == '__main__':
    check()
