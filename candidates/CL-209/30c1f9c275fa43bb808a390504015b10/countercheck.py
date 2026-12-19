from fractions import Fraction as Q


def gain(m, j, r):
    return r * (m - j) * (j + 1) / m


def level(m, j, r):
    return gain(m, 0, r) if j == 0 else gain(m, j, r) + gain(m, j-1, r)


windows = 0
trial_rates = 0
for m in range(2, 257):
    for r in (Q(0), Q(1, 17), Q(2, 3), Q(1), Q(7, 5), Q(11)):
        g0 = level(m, 1, r) - level(m, 0, r)
        g1 = level(m, 2, r) - level(m, 1, r)
        err = 2*r/m
        best = (g0+g1)/2
        assert g0 == 2*r - 2*r/m
        assert g1 == 2*r - 6*r/m
        assert best == 2*r - 4*r/m and best >= 0
        assert max(abs(best-g0), abs(best-g1)) == err
        assert abs(g0-g1) == 2*err
        assert r <= g0 and (g0 < 2*r if r > 0 else g0 == 0)
        if m == 2:
            assert g0 == r and g1 == -r
        if m == 3:
            assert g1 == 0
        for sign in (-1, 0, 1):
            tested = best + sign * (r + 1)/7
            assert max(abs(tested-g0), abs(tested-g1)) >= err
            trial_rates += 1
        windows += 1
for k in range(14):
    for m in (2**(k+1), 2**(k+1)+7):
        assert Q(2, m) <= Q(1, 2**k)
print(f"Exact tapered-level windows: {windows}; rational minimax trial rates: {trial_rates}; dyadic tests: 28.")
print("Negative controls: M=2 opposite signed gaps; M=3 zero second gap; r=0 both gaps zero.")
