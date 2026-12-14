from fractions import Fraction as F
from itertools import product


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def scale(a, x):
    return tuple(a * b for b in x)


def act(matrix, x):
    return tuple(dot(row, x) for row in matrix)


def transpose(matrix):
    return tuple(zip(*matrix))


def route(pr, x, y):
    return add(sub(x, pr(x)), pr(y)), add(pr(x), sub(y, pr(y)))


def delay(op, x, y):
    s, t = add(x, y), op(sub(x, y))
    return scale(F(1, 2), add(s, t)), scale(F(1, 2), sub(s, t))


def forward(pr, op, x, y, z):
    a, b = route(pr, x, y)
    return a, *delay(op, b, z)


def backward(pr, inv, a, b, c):
    y, z = delay(inv, b, c)
    return *route(pr, a, y), z


def triple_pair(x, y):
    return sum(dot(a, b) for a, b in zip(x, y, strict=True))


zero = (F(0), F(0))
projections = (
    (zero, zero),
    ((F(1), F(0)), (F(0), F(1))),
    ((F(1), F(0)), (F(0), F(0))),
    ((F(1, 2), F(1, 2)), (F(1, 2), F(1, 2))),
)
orthogonals = (
    ((F(3, 5), F(-4, 5)), (F(4, 5), F(3, 5))),
    ((F(0), F(-1)), (F(1), F(0))),
    ((F(1), F(0)), (F(0), F(-1))),
)
values = (-F(2), F(0), F(1, 3))
count = 0
for mat, u in product(projections, orthogonals):
    pr = lambda x: act(mat, x)
    op = lambda x: act(u, x)
    inv = lambda x: act(transpose(u), x)
    for a, b, c, d, e, f in product(values, repeat=6):
        x, y, z = (a, b), (c, d), (e, f)
        l = (x, y, z)
        k = (y, z, sub(x, y))
        fl, fk = forward(pr, op, *l), forward(pr, op, *k)
        assert backward(pr, inv, *fl) == l
        assert forward(pr, op, *backward(pr, inv, *l)) == l
        assert triple_pair(fl, fk) == triple_pair(l, k)
        residual, plus, minus = forward(pr, op, x, zero, zero)
        assert residual == sub(x, pr(x))
        assert add(plus, minus) == pr(x)
        assert sub(plus, minus) == op(pr(x))
        count += 1
example = forward(lambda x: act(projections[2], x), lambda x: act(orthogonals[1], x),
                  (F(1), F(1)), zero, zero)
assert tuple(dot(v, v) for v in example) == (F(1), F(1, 2), F(1, 2))
print(f"{count} exact controls and one all-positive endpoint passed.")
