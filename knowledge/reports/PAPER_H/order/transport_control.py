"""High-precision finite checks for the two reflections on their joint span."""
from decimal import Decimal as D, getcontext

if not __debug__:
    raise RuntimeError("Enable assertions")

getcontext().prec = 72
one = D(1)
zero = D(0)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y))


def reflection(x, normal):
    k = 2*dot(x, normal)/dot(normal, normal)
    return tuple(a-k*b for a, b in zip(x, normal))


def unit(j):
    return tuple(one if j == i else zero for i in range(4))


def check(p, q):
    a = D((p-1)*q)/D(p*(q-1))
    lam = D(p-1)/D(p**3)
    b = a*(lam/(one-lam)).sqrt()
    w, y = unit(0), unit(1)
    v = (a, b, (one-a*a-b*b).sqrt(), zero)
    t = unit(3)
    first = minus(w, v)
    z = reflection(y, first)
    second = minus(z, t)

    def transfer(x):
        return reflection(reflection(x, first), second)

    tol = D('1e-48')
    assert abs(dot(first, first) - 2*(one-a)) < tol
    assert abs(dot(second, second) - 2) < tol
    for x, target in [(w, v), (y, t)]:
        assert max(map(abs, minus(transfer(x), target))) < tol
    for i in range(4):
        for j in range(4):
            assert abs(dot(transfer(unit(i)), transfer(unit(j))) - int(i == j)) < tol
    if q == p+1:
        assert abs(2*(one-a) - D(2)/D(p*p)) < tol
    assert a < 1


cases = [(p, q) for p in list(range(2, 80))+[1000, 1000000] for q in (p+1, 2*p, p*p)]
for pair in cases:
    check(*pair)
print(f"PASS {len(cases)} reflection-extension checks at 72 decimal digits, not a proof.")
