from fractions import Fraction as Q


def diagonal_count(q, x):
    if x < 0:
        return 0
    m = 1
    level = q - 1
    while level <= x:
        m += level
        level *= q
    return m


intervals = 0
for q in range(2, 33):
    assert diagonal_count(q, -Q(1, 2)) == 0
    assert diagonal_count(q, 0) == 1
    for n in range(24):
        l = (q - 1) * q**n
        u = q * l
        for x in [Q(l), Q(l + u, 2), u - Q(1, 2**(n+1)), u - Q(1, 2)]:
            v = diagonal_count(q, x)
            assert v == q**(n+1)
            assert Q(1, q-1) < v/x <= Q(q, q-1)
            assert Q(diagonal_count(q, q*x))/(q*x) == v/x
            intervals += 1
        assert diagonal_count(q, u) == q**(n+2)
        assert Q(diagonal_count(q, l), l) == Q(q, q-1)
        err = Q(diagonal_count(q, u-Q(1, 2)))/(u-Q(1, 2)) - Q(1, q-1)
        assert err == Q(1, (q-1)*(2*u-1))
print(f"{intervals} exact rational chamber controls and 744 endpoint pairs; PASS")
