from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

def advance(state):
    touched = [(0, 0), (1, 0), (2, -1)]
    delta = F(2, 3) * sum(state.get(i, 0) for i in touched)
    new = state.copy()
    for i in touched:
        new[i] = new.get(i, 0) - delta
    return {(j, n + 1): v for (j, n), v in new.items() if v}

def packet(n, x, y, u):
    return {i: v for i, v in zip([(0, n), (1, n), (2, n-1)], (x, y, u)) if v}

count = 0
for x, y, u in product(range(-6, 7), repeat=3):
    state = packet(-1, x, y, u)
    a, b, c = F(x-2*y-2*u, 3), F(y-2*x-2*u, 3), F(u-2*x-2*y, 3)
    for n in range(16):
        state = advance(state)
        assert state == (packet(0, x, y, u) if n == 0 else packet(n, a, b, c))
        assert sum(v*v for v in state.values()) == x*x+y*y+u*u
        count += 1
    if abs(x) == abs(y) and not u and x:
        assert abs(a) == abs(b) and a and b
    if not x and not y and u:
        assert a == b and a
    if not u and x and y:
        assert (not a) == (x == 2*y)
        assert (not b) == (y == 2*x)
print(count, "exact updates passed")
