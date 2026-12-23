"""Ordered heralds and dose errors, Paper E. Python 3.9+, standard library.
The numbers describe scenario calculations. No laboratory event file is used.
"""
import csv
from functools import lru_cache
from math import acos, cos, erf, erfc, expm1, floor, fsum, hypot, isqrt, pi, sin, sqrt
from pathlib import Path

PHI = acos(0.75)
LAGS = (100, 752)
A, B, NOISE, N = 0.01703, 0.01090, 9.0e-6, 17145000
EXAMPLE = Path(__file__).resolve().parents[1] / 'evidence' / 'completions_9.csv'


def arc(center, width):
    start = (center - width/2) % 1
    end = start + width
    if end <= 1:
        return [(start, end)]
    return [(start, 1.), (0., end-1)]


def b_set(parity, displacement, p, b):
    parts = sorted(arc(-(displacement+parity)*p, p) +
                   arc(0.5-(displacement+1-parity)*p, b))
    edges = [0.]
    for lo, hi in parts:
        assert lo >= edges[-1]
        edges += [lo, hi]
    edges.append(1.)
    return list(zip(edges[1-parity::2], edges[2-parity::2]))


@lru_cache(maxsize=None)
def h6(lag, angle=PHI):
    """Arc intersection at any integer lag. Irrational angle/pi assumed."""
    p = angle/pi
    b = acos(2*sin(angle)-cos(angle))/pi
    assert 0 < b and 0 < p < 0.25 and 3*p+b < 1 and 2*p+b < 1
    bb = 0.
    for even_odd in (0, 1):
        for u, v in b_set(even_odd, 0, p, b):
            for x, y in b_set((even_odd+lag) % 2, lag, p, b):
                bb += max(0., min(v, y)-max(x, u))
    return max(0., 2*(1-bb))


def independent(lag, angle=PHI):
    return 1-0.5*cos(2*lag*angle)


def weights(lag, h, extra):
    """Conditional true distance. Start at a mode to avoid underflow."""
    assert 0 < h <= 1 and lag >= 1
    if h == 1:
        yield lag, 1.
        return
    if extra:
        mode = 1+min(lag-1, floor(lag*h))

        def ratio(m):
            return ((lag-m)/m)*(h/(1-h))
    else:
        mode = lag+floor((lag-1)*(1-h)/h)

        def ratio(m):
            return (m/(m-lag+1))*(1-h)

    yield mode, 1.
    m, w = mode, 1.
    while m > (1 if extra else lag):
        w /= ratio(m-1)
        m -= 1
        yield m, w
    m, w = mode, 1.
    while not extra or m < lag:
        r = ratio(m)
        if r < 1 and w*r < 1e-16*(1-r):
            break
        w *= r
        m += 1
        yield m, w


def mixed(lag, h, extra=False):
    ws = list(weights(lag, h, extra))
    total = fsum(w for m, w in ws)
    first = fsum(w*h6(m) for m, w in ws)/total
    second = fsum(w*independent(m) for m, w in ws)/total
    mean = fsum(w*m for m, w in ws)/total
    z = complex(cos(2*PHI), sin(2*PHI))
    if extra:
        generating = z*(1-h+h*z)**(lag-1)
        expected = 1+(lag-1)*h
    else:
        generating = (h*z/(1-(1-h)*z))**lag
        expected = lag/h
    assert abs(mean-expected) < 1.e-10
    assert abs(second-(1-0.5*generating.real)) < 1.e-11
    return first, second


def gaussian_bound(lag, sigma):
    assert lag % 2 == 0 and sigma > 0
    v = -expm1(-4*sigma*sigma)
    u = 1-v
    return (min(2., sqrt(2*(u*(sin(lag*PHI)/sin(PHI))**2+lag*v))),
            1-0.5*u*cos(2*lag*PHI))


def probability(halfwidth, rms):
    return erf(halfwidth/(sqrt(2)*rms))


def finite_guarantee():
    """Lower bounds on three floor-preserving perturbation radii."""
    scale = 10**36
    root = isqrt(7*scale**2)
    u, v, d = 1, 0, 1
    bounds = [(scale, 0)]*3
    labels = []
    previous = 0
    print('Horizon and conservative radii (margin, dose, step), with limiting indices')
    for n in range(1, 6001):
        u, v, d = u-21*v, 3*u+v, 8*d
        a = 3*u+7*v-3*d
        low, high = sorted((a*root, a*(root+1)))
        lo = n*scale//2 + low//(28*d)
        hi = n*scale//2 - (-high)//(28*d)
        k = lo//scale
        assert hi//scale == k and lo % scale > 0
        dist = min(lo % scale, scale-hi % scale)
        assert dist > 0
        for j, divisor in enumerate((1, n, n+2)):
            bounds[j] = min(bounds[j], (dist//divisor, n))
        if n > 1:
            assert k-previous in (0, 1)
            labels.append('A' if k > previous else 'B')
        previous = k
        if n in (102, 754, 2049, 6000):
            print(n, ' '.join(f'{v//10**18}e-18 at {index}' for v, index in bounds))
    assert bounds[1][0] > 22*10**26 and bounds[2][0] > 219*10**25
    return labels


def timing(labels):
    with EXAMPLE.open(newline='') as stream:
        rows = list(csv.DictReader(stream))
    assert len(rows) == 6000 and not rows[0]['arm']
    time, delay, arm = [], [], []
    start = 4
    for k, row in enumerate(rows[1:], 1):
        assert int(row['block']) == k
        assert row['arm'] in ('A', 'B') and row['contact'] in ('early', 'late')
        hold = int(row['extra_until_full'])
        offset = (3 if row['contact'] == 'early' else 4)+hold
        t = int(row['H12_corrected'])
        assert t == start + offset
        assert int(row['H12_raw']) == t + (100 if row['arm'] == 'B' else 0)
        start += 4+hold
        assert start-t == int(row['contact'] == 'early')
        arm.append(row['arm'])
        time.append(t)
        delay.append(offset)
    assert labels == arm
    assert start == 33568
    assert min(y-x for x, y in zip(time, time[1:])) == 4
    print('H12 schedule, active rows, source ticks, completion offset range',
          len(arm), start, min(delay), max(delay))
    for lag in LAGS:
        pairs = len(arm)-lag
        spans = [time[i+lag]-time[i] for i in range(pairs)]
        both = [d for i, d in enumerate(spans) if arm[i]=='B' and arm[i+lag]=='A']
        print('lag, time range, BA time range', lag, min(spans), max(spans), min(both), max(both))
        print('gate center   pairs   B   A   BA   G')
        for center in (None, 4, 5, 6):
            def passed(i, a):
                return arm[i] == a and (center is None or delay[i] == center)

            x = {i for i in range(pairs) if passed(i, 'B')}
            y = {i for i in range(pairs) if passed(i+lag, 'A')}
            count = len(x & y)
            print(center, pairs, len(x), len(y), count, f'{pairs*count/(len(x)*len(y)):.8f}')
            if center is None:
                assert count == len(both) == (42 if lag == 100 else 3)
            if center == 5:
                assert count == (12 if lag == 100 else 0)


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for lag, value in ((0, 0), (1, 0.9282375), (2, 1.832404),
                       (100, 0.0294061546205), (752, 0.0015922742975)):
        assert abs(h6(lag)-value) < (3e-7 if lag in (1, 2) else 4e-12)
    print('Ratio of expected frequencies. Each lag shows H6, independent rotating.')
    print('scenario   h    lag100   lag752')
    for extra in (False, True):
        for rate in (1., 0.999999, 0.99999, 0.9999, 0.999, 0.99, 0.95, 0.56, 0.196):
            scores = [mixed(lag, rate, extra) for lag in LAGS]
            print('extra' if extra else 'miss', f'{rate:.6f}',
                  '  '.join(f'{x:.8f} {y:.8f}' for x, y in scores))
    print('Constant angle shift, radians. Each lag shows H6, independent rotating.')
    for d in (-1.e-3, -1.e-4, -1.e-5, -1.e-6, 0., 1.e-6, 1.e-5, 1.e-4, 1.e-3):
        print(f'{d:+.1e}', '  '.join(f'{h6(l, PHI+d):.8f} {independent(l, PHI+d):.8f}' for l in LAGS))
    print('Independent Gaussian angle jitter RMS in radians. Each lag shows H6 upper bound, independent rotating.')
    for sigma in (1.e-6, 1.e-4, 1.e-3, 5.e-3, 1.e-2):
        print(f'{sigma:.1e}', '  '.join(f'{x:.8f} {y:.8f}' for x, y in (gaussian_bound(l, sigma) for l in LAGS)))
    print('Scale only, taking spacelike Table I marginals across runs.')
    print('lag, clean H6, with noise, expected counts clean, with noise, independent rotating with noise')
    w = (1-NOISE/A)*(1-NOISE/B)
    for lag in LAGS:
        g = h6(lag)
        noisy = 1+w*(g-1)
        count = (N-lag)*A*B
        print(lag, f'{g:.8f} {noisy:.8f} {count*g:.3f} {count*noisy:.3f} {count*(1+w*(independent(lag)-1)):.3f}')
    print('Jitter conventions. Gate acceptance in a centered 1 ns window, half widths 0.45,0.50,0.55 ns')
    for name, scale in (('RMS', 1.), ('FWHM', 2.3548200450309493)):
        rms = hypot(0.4, 1.2)/scale
        print(name, ' '.join(f'{probability(width, rms):.6f}' for width in (.45, .5, .55)))
        print('  end minus half a tick: acceptance and probability of |error| >= 3',
              f'{0.5*probability(1., rms):.8f} {erfc(3/(sqrt(2)*rms)):.8g}')
    timing(finite_guarantee())


if __name__ == '__main__':
    main()
