"""Exact controls for CL-179 and CL-180. The scalar round uses clean right inlets."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Python optimization disables checks")


def test(p):
    lam = Q(p-1, p**3)
    a = 1 - 8*lam*(1-lam)
    d = 1-a*a
    assert a > 0 and d > 0
    # y = beta * t, so no numerical square root enters the reference calculation.
    x, t, mass = Q(1), Q(0), Q(0)
    for n in range(1, 25):
        old = d*t*t
        x, t = a*x-d*t, x+a*t
        assert x*x+d*t*t == 1
        delta = d*t*t-old
        mass += max(delta, 0)
        if p == 2 and n == 3:
            assert mass == Q(29295, 16384)
        if n % 2:
            prev = delta
            X, Y = x*x-d*t*t, 2*x*t
        else:
            assert prev == d*(a*Y-X) and delta == d*(a*Y+X)
            assert prev**2 + delta**2 >= 2*a*a*d*d
            assert mass >= (n//2)*a*a*d*d

    # Store real amplitudes as u + v*beta with beta² = d.
    z, one, beta = (Q(0), Q(0)), (Q(1), Q(0)), (Q(0), Q(1))
    def rotate(x, y):
        return ((a*x[0]-d*y[1], a*x[1]-y[0]), (d*x[1]+a*y[0], x[0]+a*y[1]))

    def run(bank, right):
        record = z
        out = []
        for _ in range(2):
            bank, record = rotate(bank, record)
            bank, fresh = rotate(bank, right[0])
            right = [z, fresh] + right[1:]
            out.append(right)
        return out

    def sq(x):
        assert x[0]*x[1] == 0
        return x[0]**2+d*x[1]**2

    output = run(z, [one, z, z])
    assert sum(sq(v[1]) for v in output) == a*a*(1+d*d)
    assert sum(sq(v[2]) for v in output) == a*a
    for initial in ([z, one, z], [z, z, one]):
        assert all(v[0] == z for v in run(z, initial))
    for sign in (-1, 1):
        output = run(one, [(Q(0), Q(sign)), z, z])
        assert output[0][1] == output[1][2]
        assert sq(output[1][2]) == (1+sign)**2*a*a*d


for arity in range(2, 65):
    test(arity)
print("63 arities, 1512 reference increments, 756 paired bounds, 315 two-round preparations")
