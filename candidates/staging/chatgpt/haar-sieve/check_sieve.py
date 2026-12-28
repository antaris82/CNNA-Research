from fractions import Fraction
from math import gcd, isqrt, prod


def primes_through(cutoff):
    return [n for n in range(2, cutoff + 1)
            if all(n % d for d in range(2, isqrt(n) + 1))]


def normalized_trace(arity, depth):
    rates = [(arity - 1) * arity**level for level in range(depth)]
    return (arity - 1) * sum(Fraction(rate, rate**2) for rate in rates)


def check_selection(arities, cutoff, depth):
    density = prod(1 - Fraction(1, q) for q in arities)
    trace = prod(normalized_trace(q, depth) for q in arities)
    residual = prod(1 - Fraction(1, q**depth) for q in arities)
    assert density * trace == residual
    if depth >= 2:
        finite_bound = Fraction(cutoff - 1, cutoff * 2**(depth - 2))
        assert 0 <= 1 - residual <= finite_bound <= Fraction(1, 2**(depth - 2))
    return density, residual


for cutoff in range(51):
    primes = primes_through(cutoff)
    for depth in range(9):
        density, _ = check_selection(primes, max(1, cutoff), depth)
        if cutoff <= 7:
            period = prod(primes)
            assert density == Fraction(sum(gcd(j, period) == 1 for j in range(period)), period)
        check_selection(list(range(2, cutoff + 1)), max(1, cutoff), depth)
        check_selection(list(range(3, cutoff + 1, 2)), max(1, cutoff), depth)
assert check_selection([2, 3, 5], 5, 2) == (Fraction(4, 15), Fraction(16, 25))
print('PASS: exact rationals for 51 cutoffs, 9 depths and 3 selections per case.')
print('PASS: full period counts through cutoff 7 and worked example y=5, N=2.')
