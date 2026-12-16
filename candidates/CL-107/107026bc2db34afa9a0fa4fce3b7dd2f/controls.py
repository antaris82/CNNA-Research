from fractions import Fraction as Q
from itertools import product

zero = (Q(0), Q(0))
one = (Q(1), Q(0))

def add(z, w):
    return z[0] + w[0], z[1] + w[1]

def mul(z, w):
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c

def scale(a, z):
    return a*z[0], a*z[1]

def conj(z):
    return z[0], -z[1]

def norm(z):
    return z[0]**2 + z[1]**2

def summed(xs):
    a = zero
    for z in xs:
        a = add(a, z)
    return a

units = [(-Q(1), Q(0))] + [
    ((1-t*t)/(1+t*t), 2*t/(1+t*t)) for t in (Q(k, 3) for k in range(-4, 5))
]
starts = [(Q(1, 2), Q(2, 3)), (Q(2, 3), -Q(1, 3)), zero]
count = 0
for u, v, n, z, w in product(units, units, range(1, 9), starts, starts):
    q = mul(u, conj(v))
    us, vs, qs = one, one, one
    cross, axis = [], []
    for _ in range(n):
        cross.append(mul(mul(us, z), conj(mul(vs, w))))
        axis.append(qs)
        us, vs, qs = mul(u, us), mul(v, vs), mul(q, qs)
    g = summed(axis)
    assert add(g, qs) == add(one, mul(g, q))
    f = scale(Q(1, n), g)
    actual = scale(Q(1, n), summed(cross))
    assert scale(Q(1, n), summed(cross)) == mul(f, mul(z, conj(w)))
    a, b, k = norm(z), norm(w), norm(actual)
    assert a*b-k == a*b*(1-norm(f))
    assert (a*b-k > 0) == (a*b > 0 and n >= 2 and q != one)
    assert mul(scale(-1, u), conj(scale(-1, v))) == q
    count += 1
assert summed([]) == zero
print(f'{count} exact window controls passed; empty unnormalized sum is zero')
