from fractions import Fraction
from math import gcd, isqrt, prod


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def density(primes):
    return prod((1 - Fraction(1, p) for p in primes), start=Fraction(1))


def survivors(x, primes):
    period = prod(primes)
    return sum(gcd(n, period) == 1 for n in range(1, x.__floor__() + 1))


def remainder(x, primes):
    return survivors(x, primes) - x * density(primes)


assert __debug__
assert survivors(Fraction(100), [2, 3, 5]) == 26
assert survivors(Fraction(101), [2, 3, 5]) == 27
assert remainder(Fraction(100), [2, 3, 5]) == Fraction(-2, 3)
assert remainder(Fraction(101), [2, 3, 5]) == Fraction(1, 15)

recursions = 0
bounds = 0
for y in range(31):
    primes = [p for p in range(2, y + 1) if prime(p)]
    rho = density(primes)
    traces = {
        depth: prod((sum(Fraction(1, p**j) for j in range(depth)) for p in primes), start=Fraction(1))
        for depth in range(3, 9)
    }
    for denominator in (1, 2, 3, 7):
        for numerator in range(121):
            x = Fraction(numerator, denominator)
            count = survivors(x, primes)
            error = count - x * rho
            if primes and primes[-1] == y:
                previous = primes[:-1]
                assert error == remainder(x, previous) - remainder(x / y, previous)
                recursions += 1
            for depth, trace in traces.items():
                delta = error - (count - x / trace)
                assert 0 <= delta <= x * rho * Fraction(1, 2**(depth - 3))
                bounds += 1

print(f"Exact rational controls passed for {recursions:,} prime steps and {bounds:,} Haar bounds.")
print("The exact cutoff-5 count remainders at 100 and 101 are -2/3 and +1/15.")
