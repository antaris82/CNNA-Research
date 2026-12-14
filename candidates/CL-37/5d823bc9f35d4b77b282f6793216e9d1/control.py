from fractions import Fraction as Q
from itertools import product
from math import atan2, acos, cos, sin, sqrt


def weight(n):
    return Q(n, n + 1)


def old_frame(a, m):
    return complex(sqrt(a), 0), complex(sqrt(a) * m, sqrt(m * (1 - a * m)))


def pair(u, v):
    return (u.conjugate() * v).real


def left_rotation(a, z, m):
    u, common = old_frame(a, m)
    v, common_new = old_frame(z, m)
    u -= pair(u, common) / pair(common, common) * common
    v -= pair(v, common_new) / pair(common_new, common_new) * common_new
    return (v / abs(v)) / (u / abs(u))


exact = 0
for k, l in product(range(1, 41), repeat=2):
    a, m = weight(k), weight(l)
    assert 0 < a < weight(k + 1) < 1 and 0 < m < weight(l + 1) < 1
    assert 0 < a * (1 - a * m) ** 3 < 1
    assert m - a * m * m == m * (1 - a * m) > 0
    exact += 1

numerical = 0
for i, j, k, l in product(range(1, 8), range(1, 5), range(1, 8), range(1, 5)):
    a, z, m, n = weight(i), weight(i + j), weight(k), weight(k + l)
    angle = acos(sqrt(z * m)) - acos(sqrt(a * m)) - acos(sqrt(z * n)) + acos(sqrt(a * n))
    direct = left_rotation(a, z, m) / left_rotation(a, z, n)
    assert abs(direct - complex(cos(angle), sin(angle))) < 1e-12
    assert atan2(direct.imag, direct.real) >= float((z - a) * (n - m) / 4) - 1e-12
    numerical += 1

for n in [2, 5, 50, 500]:
    a, z = weight(n), weight(n + 1)
    direct = left_rotation(a, z, a) / left_rotation(a, z, z)
    assert 0 < atan2(direct.imag, direct.real) < (1 / n)

print(f"{exact} exact rational Gram and derivative-denominator controls PASS")
print(f"{numerical} floating-point direct residual rotations compared with the angle formula PASS")
print("4 equal-size small-angle fixtures PASS; numerical controls are not proof evidence")
