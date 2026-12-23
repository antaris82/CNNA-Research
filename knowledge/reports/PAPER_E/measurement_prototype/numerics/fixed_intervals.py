#!/usr/bin/env python3
"""Outward dyadic audit of the original scalar recurrence and a recontact proposal."""
from collections import Counter
import csv
from fractions import Fraction
from functools import lru_cache
from math import isqrt
import sys


class Narrower(Exception):
    pass


@lru_cache(maxsize=1)
def inputs(n, bits):
    """Endpoints in units of 2^-bits. No rounded trigonometric evaluations."""
    u = 1 << bits
    h = isqrt(7*u*u)
    # w_A(k) = 1/2 - t_k sqrt(7) / 4^(k+1).
    t, s = 0, 3
    stream = []
    for k in range(n):
        low, high = sorted((-t*h, -t*(h+1)))
        a = u//2 + (low >> (2*k+2))
        b = u//2 - ((-high) >> (2*k+2))
        if not 0 < a <= b < u:
            raise Narrower
        stream.append(((a, b), (u-b, u-a)))
        t, s = s, s-16*t
    return stream


def trace(w, gain, kappa, bits):
    """One local arm. Full, partial and unlit cases are decided by intervals."""
    u = 1 << bits
    p, q = gain.numerator, gain.denominator
    d = q*u
    y0 = y1 = m0 = m1 = 0
    open_cells = []
    first = None
    longest = partial = 0
    blocks = []
    min_gap, max_gap = 0, 0
    for k, (a, b) in enumerate(w):
        done = 0
        for j, r in enumerate((0, 0, 81, 256)):
            y0 += a*r//337
            y1 -= (-b*r)//337
            # Read old lamp mass before growing older cells. No fresh feedback loop.
            x0 = (y0-m1-u)*p
            x1 = (y1-m0-u)*p
            if kappa:
                # Remove exactly the integer endpoint sums used to form m0,m1.
                # This recovers the completed count, scaled by u, in both.
                m0 -= sum(c[0] for c in open_cells)
                m1 -= sum(c[1] for c in open_cells)
                if m0 != m1 or m0 % u:
                    raise ArithmeticError('inconsistent pending ledger')
                still = []
                for lo, hi, age in open_cells:
                    if kappa*lo >= u:
                        m0 += u
                        m1 += u
                        done += 1
                        longest = max(longest, age+1)
                    elif kappa*hi < u:
                        # F(l) = 1 - (1-l)(1-kappa*l)^2, increasing below saturation.
                        l = u + ((-(u-lo)*(u-kappa*lo)**2) >> (2*bits))
                        h = u - (((u-hi)*(u-kappa*hi)**2) >> (2*bits))
                        still.append((l, h, age+1))
                        m0 += l
                        m1 += h
                    else:
                        raise Narrower
                open_cells = still
            if x1 <= 0:
                pass
            elif x0 >= d:
                done += 1
                m0 += u
                m1 += u
            elif 0 < x0 and x1 < d:
                if first is None:
                    first = (k, j)
                partial += 1
                # f(x/d) = 1 - (1-x/d)^2. Floor lower endpoint, ceil upper.
                l = u + (-(d-x0)**2)//(q*d)
                h = u - (d-x1)**2//(q*d)
                m0 += l
                m1 += h
                if kappa:
                    open_cells.append((l, h, 0))
            else:
                raise Narrower
            if y0 > y1 or m0 > m1:
                raise ArithmeticError('inverted interval')
            min_gap = min(min_gap, y0-m1)
            max_gap = max(max_gap, y1-m0)
        blocks.append(done)
    return blocks, first, partial, longest, len(open_cells), min_gap, max_gap, m0, m1


def decimal(x, bits, up=False):
    a = -((-x*10**6) >> bits) if up else (x*10**6 >> bits)
    return ('-' if a < 0 else '') + '%d.%06d' % divmod(abs(a), 10**6)


def evaluate(n, gain, kappa, bits):
    data = inputs(n, bits)
    a, b = [trace((pair[i] for pair in data), gain, kappa, bits) for i in (0, 1)]
    total = [x+y for x, y in zip(a[0], b[0])]
    if total[0] != 0:
        raise ArithmeticError('block 0 lit')
    k, j, arm = min((z[1][0], z[1][1], i) for i, z in zip('AB', (a, b)) if z[1] is not None)
    all_counts = Counter(total[1:])
    after = Counter(total[k+1:])
    first = lambda test: next((i for i in range(1, n) if test(total[i])), '-')
    large = first(lambda c: c > 2)
    witness = '-' if large == '-' else f'{large}=A{a[0][large]}+B{b[0][large]}'
    return [n, str(gain), kappa, bits, k, arm + str(j), total[k], first(lambda c: c == 0),
            first(lambda c: c >= 2), a[2], b[2], all_counts[0], all_counts[2],
            sum(v for i, v in all_counts.items() if i > 2), witness, n-1-all_counts[1],
            after[0], after[2], n-k-1, max(a[3], b[3]), a[4]+b[4],
            decimal(min(a[5], b[5]), bits), decimal(max(a[6], b[6]), bits, True),
            decimal(a[7]+b[7], bits), decimal(a[8]+b[8], bits, True)]


def main():
    if len(sys.argv) > 2 or (len(sys.argv) == 2 and sys.argv[1] != '--extra'):
        raise SystemExit('usage: fixed_intervals.py [--extra]')
    extra = 256 if len(sys.argv) > 1 else 0
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow('N K KP kappa bits first_partial at completions_there first_zero first_multi '
                 'partial_A partial_B zero two more_than_two first_large defects post_zero post_two '
                 'post_blocks max_age pending_regen gap_lower gap_upper M_lower M_upper'.split())
    price = Fraction(3033, 1024)
    cases = [(k, 0, n) for k, n in [(280,2049), (1994,2049), (280,6000), (1995,6000), (20000,6000)]]
    cases += [(k, r, 6000) for k in (280, 1995) for r in (2, 64)]
    cases += [(Fraction(g)/price, r, 6000) for g in (50,200,829,5909) for r in (0,2,64)]
    cases += [(1/price, 0, 5000)]
    for k, r, n in cases:
        for bits in (256, 512, 1024, 2048, 4096, 8192, 16384):
            try:
                row = evaluate(n, price*k, r, bits+extra)
                out.writerow([n, str(k)] + row[1:])
                sys.stdout.flush()
                break
            except Narrower:
                continue
        else:
            raise ArithmeticError(f'unresolved contact for K={k}, kappa={r}')


if __name__ == '__main__':
    main()
