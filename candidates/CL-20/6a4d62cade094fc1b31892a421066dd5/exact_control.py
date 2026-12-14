from itertools import product


def mul(a, b):
    return tuple(sum(a[i*2+k]*b[k*2+j] for k in range(2))
                 for i in range(2) for j in range(2))


z = (0, 0, 0, 0)
i = (1, 0, 0, 1)
p = (1, 0, 0, 0)
q = (0, 0, 0, 1)
matrices = list(product(range(-2, 3), repeat=4))
units = [tuple(int(j == k) for j in range(4)) for k in range(4)]
assert mul(p, q) == mul(q, p) == z
assert tuple(a+b for a, b in zip(p, q)) == i
commuters = [a for a in matrices if all(mul(a, b) == mul(b, a) for b in units)]
assert all(a[1] == a[2] == 0 and a[0] == a[3] for a in commuters)
assert mul(units[2], p) == units[2]
assert mul(q, mul(units[2], p)) == units[2]
assert mul(p, units[1]) != mul(units[1], p)
assert all(mul(q, mul(a, p)) == z for a in matrices if a[1] == a[2] == 0)
print("625 exact 2x2 matrix controls; disjoint projections, scalar center, and nonfactor control PASS")
