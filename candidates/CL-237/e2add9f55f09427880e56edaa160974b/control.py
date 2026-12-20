from fractions import Fraction as Q
from itertools import product

zero = (Q(0),) * 6
unit = [tuple(Q(j == k) for j in range(6)) for k in range(6)]

def add(x, z):
    return tuple(a + b for a, b in zip(x, z, strict=True))

def scale(a, x):
    return tuple(a * u for u in x)

def energy(x):
    return sum(u * u for u in x)

def turn(x, indices, *, flip_last=False):
    z = list(x)
    for k, j in enumerate(indices):
        z[indices[(k + 1) % len(indices)]] = -x[j]
    if flip_last:
        z[-1] = -x[-1]
    return tuple(z)

def U(x):
    return turn(x, (0, 1, 2), flip_last=True)

def V(x):
    return turn(x, (2, 3, 4))

def cube(f, x):
    return f(f(f(x)))

def mean(x):
    return scale(Q(1, 2), add(cube(U, x), cube(V, x)))

def cost(x):
    return energy(scale(Q(1, 2), add(cube(U, x), scale(-1, cube(V, x)))))

y = unit[5]
comparisons = 0
for a, b in product(range(1, 33), repeat=2):
    r, q = scale(a, unit[1]), scale(b, unit[4])
    delta = energy(r) - energy(q)
    x = add(r, scale((delta - 1) / 2, y))
    z = add(q, scale((delta + 1) / 2, y))
    assert mean(x) == mean(z) == zero
    assert energy(x) == energy(z) == cost(x) == cost(z)
    assert cost(U(x)) < cost(V(x))
    assert cost(V(z)) < cost(U(z))
    assert cost(U(x)) < cost(x) and cost(V(z)) < cost(z)
    comparisons += 1

assert cost(y) == cost(U(y)) == cost(V(y)) == 1
words = 0
for n in range(10):
    for w in product((U, V), repeat=n):
        z = y
        for f in reversed(w):
            z = f(z)
        assert mean(z) == zero and cost(z) == energy(z) == 1
        words += 1
for f, x in ((U, unit[1]), (V, unit[4])):
    assert cube(f, cube(f, x)) == x
    assert cost(f(x)) < cost(x)
    steps = [x]
    for _ in range(6):
        steps.append(f(steps[-1]))
    assert any(cost(a) < cost(b) for a, b in zip(steps, steps[1:]))

print(f"RATIONAL_CONTROL_PASS independent signed-permutation fixtures: {comparisons} matched opposite pairs; {words} hidden words; both cycles have increases and decreases")
