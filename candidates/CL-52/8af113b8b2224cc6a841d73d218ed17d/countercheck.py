from fractions import Fraction as Q
from itertools import product

u_raw, v_raw = (1, 1, 0), (0, 1, -1)

def dot(x, y):
    return sum(a * b for a, b in zip(x, y))

assert [dot(u_raw, u_raw), dot(v_raw, v_raw), dot(u_raw, v_raw)] == [2, 2, 1]
checked = 0
for i, j, k in product(range(25), range(-12, 13), range(25)):
    a, b, d = (Q(t, 24) for t in (i, j, k))
    if b*b > min(a*d, (1-a)*(1-d)):
        continue
    base = (3*a+d)/4
    radical = b/2
    assert 0 <= base <= 1
    assert 3*radical**2 <= min(base**2, (1-base)**2)
    assert b <= Q(1, 2)
    if b == Q(1, 2):
        assert (base, radical) == (Q(1, 2), Q(1, 4))
    checked += 1
assert checked > 0
print(f"{checked} rational effects and the exact native raw Gram fixture passed")
