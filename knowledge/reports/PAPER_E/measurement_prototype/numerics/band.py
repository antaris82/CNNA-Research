#!/usr/bin/env python3
"""All-time H11 onset bounds. Integer arithmetic, closed outward dyadic boxes."""
from functools import lru_cache
from math import isqrt

BITS = 128
D = 1 << BITS
SQ = isqrt(7*D*D)
HISTORY = 120
G0 = 337*D//256
G1 = 1368916732215*D//10**12 + 1
G2 = 1368916732216*D//10**12
T = -19972297912236*D//10**14
WIDTH = 2*D//10**15
BLOCK = 60606448852625


def ceil(x, y):
    return -((-x)//y)


def basis(n):
    # (u + i sqrt(7) v)/d = exp(2ij phi).
    u, v, d = 1, 0, 1
    for _ in range(n):
        yield u, v, d
        u, v, d = u-21*v, 3*u+v, d*8


@lru_cache(maxsize=16384)
def endpoint(t):
    # t/D = tan(p/2). Rows contain (1 + cos(p-2j phi))/2.
    a, b = D*D - t*t, 2*t*D
    c = D*D + t*t
    rows = []
    for u, v, d in basis(HISTORY+1):
        m, n = sorted((v*b*SQ, v*b*(SQ+1)))
        num = D*(d*c+u*a)
        rows.append(((num+m)//(2*d*c), ceil(num+n, 2*d*c)))
    return rows


def weights(t0, t1):
    # Linear interpolation error for |second derivative| <= 4.
    err = ceil((t1-t0)**2, 2*D)
    return [(max(0, min(lo, l)-err), min(D, max(hi, h)+err))
            for (lo, hi), (l, h) in zip(endpoint(t0), endpoint(t1))]


def transfer(lo, hi, g, G):
    # Argument interval [lo,hi]/D encloses u = residual + dose - 1.
    # The law decreases in gain. On u >= 0 it is convex in u.
    if not (-D <= lo <= hi <= D and D <= g <= G):
        raise ArithmeticError('input out of range')
    if hi <= 0:
        return lo+D, hi+D
    left = max(0, lo)
    den = 2*G*G
    critical = D*D*(2*G-D)
    if den*left <= critical <= den*hi:
        a = (D*D*(4*G-D))//(4*G*G)
    else:
        x = hi if den*hi < critical else left
        a = x + (max(0, D*D-G*x)**2 >> (3*BITS))
    b = max(x + ceil(max(0, D*D-g*x)**2, D**3) for x in (left, hi))
    if lo < 0:
        a, b = min(lo+D, a), max(b, D)
    return a, b


def late(lo, hi, x, y, g, G):
    # Advance early, then return the excess before the late response.
    l, h = transfer(lo+81*x//337-D, hi+ceil(81*y,337)-D, g, G)
    return l+256*x//337-D, h+ceil(256*y,337)-D


def tail(g, G, t0, t1):
    # Block k-HISTORY through block k, for k > HISTORY.
    lo, hi = D//2, D
    for j, (x, y) in enumerate(reversed(weights(t0, t1))):
        l, h = late(lo, hi, x, y, g, G)
        if j == HISTORY:
            return l, h
        lo, hi = transfer(l, h, g, G)
    raise ArithmeticError('empty history')


def verify_tail():
    stack = [(G0, G1, -D//4, D//4)]
    leaves = 0
    while stack:
        g, G, a, b = stack.pop()
        t = max(a, -b, 0)
        if 256*G*D < 337*(D*D+t*t) or G*tail(g, G, a, b)[1] < D*D:
            leaves += 1
            continue
        if min(G-g, b-a) < 2:
            raise ArithmeticError('unresolved box')
        if 2*(G-g) > b-a:
            c = (g+G)//2
            stack.extend([(g, c, a, b), (c, G, a, b)])
        else:
            c = (a+b)//2
            stack.extend([(g, G, a, c), (g, G, c, b)])
    print('tail boxes', leaves)


def verify_start(g, G):
    for sign in (-1, 1):
        lo = hi = 0
        for u, v, d in basis(HISTORY+1):
            t = sign*v
            l, h = sorted((t*SQ, t*(SQ+1)))
            x, y = (D*d+l)//(2*d), ceil(D*d+h, 2*d)
            l, h = late(lo, hi, x, y, g, G)
            if G*h >= D*D:
                raise ArithmeticError('startup')
            lo, hi = transfer(l, h, g, G)


def interval_mul(a, b):
    corners = [x*y for x in a for y in b]
    return min(corners)//D, ceil(max(corners), D)


def multiply(z, w):
    a, b = z
    c, d = w
    x, y = interval_mul(a, c), interval_mul(b, d)
    u, v = interval_mul(a, d), interval_mul(b, c)
    return (x[0]-y[1], x[1]-y[0]), (u[0]+v[0], u[1]+v[1])


def verify_witness():
    # Entire closed phase interval of width 2 * WIDTH/D.
    # Its late control has a strictly positive margin above saturation.
    lo, hi = T-WIDTH, T+WIDTH
    if 10**14*(G2*tail(G2, G2+1, lo, hi)[0]-D*D) <= D*D:
        raise ArithmeticError('no strict saturation certificate')
    # B: p = 2k phi - pi/2. Then tan(p/2) = -cos(2k phi)/(1+sin(2k phi)).
    step = ((D//8, D//8), (3*SQ//8, ceil(3*(SQ+1), 8)))
    z = ((D, D), (0, 0))
    for bit in bin(BLOCK)[2:]:
        z = multiply(z, z)
        if bit == '1':
            z = multiply(z, step)
    x, y = z
    den = (D+y[0], D+y[1])
    if den[0] <= 0 or max(lo*d for d in den) >= -x[1]*D or min(hi*d for d in den) <= -x[0]*D:
        raise ArithmeticError('phase outside interval')
    print('strict late completion at g = 1.368916732216, arm B, block', BLOCK)


def main():
    if not (G0 >= D and G1 < G2 and 2*(G2+1)**2 < 4*D*(G2+1)-D**2
            and 81*(G2+1) < 337*D and 16*256*(G2+1) < 17*337*D):
        raise ArithmeticError('analytic bounds')
    mid = (G0+G1)//2
    verify_start(G0, mid)
    verify_start(mid, G1)
    print('startup through', HISTORY, 'both arms, two gain boxes')
    verify_tail()
    verify_witness()


if __name__ == '__main__':
    main()
