from fractions import Fraction as Q


def term(d):
    return Q(d + 1, 2 * (d + 2) * (d + 3)**2)


def zeta_term(d):
    return Q(1, (d + 3)**2)


def half(d):
    return Q(1, 2 * (d + 2))


for d in range(256):
    assert term(d) == zeta_term(d) - half(d) + half(d + 1)
    assert 0 < term(d) < half(d) - half(d + 1)

checks = 0
for b in range(32):
    for n in range(32):
        p = sum(term(d) for d in range(b, b+n))
        s = sum(zeta_term(d) for d in range(b, b+n))
        assert p + half(b) == s + half(b+n)
        for k in (n, n+1, 2*n+1):
            q = sum(term(d) for d in range(b, b+k))
            assert p <= q <= p + half(b+n)
            checks += 1
print(f'256 exact term identities; 1024 prefixes and {checks} finite-tail bound checks passed.')
print('This rational comparator does not evaluate the infinite sum; that is the Lean result.')
