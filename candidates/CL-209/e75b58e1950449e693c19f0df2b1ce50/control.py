from fractions import Fraction as F

d = F(88, 125)
n = lambda t: int(t // d)
route = list(range(0, 88, 2)) + list(range(87, 0, -2))
assert route[0] == 0 and route[-1] == 1
assert n(1) - n(0) == 1 and n(88) - n(87) == 2

a = 1 - d*d/2
b = F(-10296, 15625)
assert a*a + b*b == 1
u, v = (a, b), (a*a-b*b, 2*a*b)
sqdist = lambda x, y: sum((i-j)**2 for i, j in zip(x, y))
assert sqdist(u, v) == d*d
mid = tuple((i+j)/2 for i, j in zip(u, v))
assert sqdist(mid, u) == sqdist(mid, v) == (d/2)**2
assert d/2 == F(44,125)
print(f'PASS rational branch counts 1/2, target distance {d}, midpoint error {d/2}.')
