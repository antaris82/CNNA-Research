"""Exact scalar regressions for the two-tick read and the order signs."""
from fractions import Fraction as Q
from itertools import product


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count = 0
    values = [Q(i, 3) for i in range(-3, 4)]
    for b in list(range(65)) + [255, 1022, 2**32]:
        lam = Q(b + 1, (b + 2)**3)
        real = 2*lam - 1
        imag_sq = 4*lam*(1-lam)
        a = real**2 - imag_sq
        h2 = 2*(1-a)
        beta = -real
        assert h2 == 16*lam*(1-lam) and 0 < h2 <= Q(16, (b+2)**2)
        assert beta > 0 and a*a + beta*beta*h2 == 1
        assert (a-1)**2 + beta*beta*h2 == h2
        assert (a-1)**2 + (beta-1)**2*h2 <= h2**2
        for x, y in product(values, repeat=2):
            # Evaluate in the formal pair ring with H^2 = h2, including both signs.
            slope = (a-1)*x, beta*y
            assert slope[0]**2 + h2*slope[1]**2 <= h2*(x*x+y*y)
            plus = ((a*x)**2+h2*(beta*y)**2, 2*a*x*beta*y)
            minus = ((a*x)**2+h2*(-beta*y)**2, 2*a*x*(-beta*y))
            assert plus[0] == minus[0] and plus[1]-minus[1] == 4*a*beta*x*y
            assert (plus == minus) == (a*x*beta*y == 0)
            count += 1
    print("Exact chart, tangent, mirror, and zero-factor cases", count)
    for w, z in product(values, repeat=2):
        r, s = w-z, w+z
        assert ((s+r)/2, (s-r)/2) == (w, z)
    print("Signed two-row inverse cases", len(values)**2)
    for n in range(1, 41):
        width = Q(1, 2**n)
        assert (width - (-width))/width == 2
        assert (width*width - (-width*width))/width == 2*width
    print("Independent sample perturbations versus normalized error", 40)


if __name__ == "__main__":
    check()
