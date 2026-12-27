from fractions import Fraction as F
from itertools import product
from collections import Counter

counts = Counter()

def check(group, condition):
    if not condition:
        raise ArithmeticError(group)
    counts[group] += 1

interval = [F(n, 4) for n in range(-9, 10)]
for a, b, d, t in product(interval, interval, interval[10:], interval):
    check('two_sided_choice', a < b or b < a+d+t or b < a+d-t)
for x, y, s in product(interval, interval, interval):
    z = x + s*y
    check('exterior_and_cross', z*z == (x*x+x*s*y)+(x*s*y+s*s*y*y))
    check('curvature', z*z+(x-s*y)**2 == 2*(x*x+s*s*y*y))
for a, b, g in product(interval[9:], interval[9:], interval[10:]):
    p, q = g*a, g*b
    check('tie', (p == (p+q)/2) == (a == b))
    check('winner', (q < p, p < q) == (b < a, a < b))
for n in range(10):
    for w in product((False, True), repeat=n):
        u, v = 1, 0
        for bit in w:
            if not bit:
                u, v = -u, -v
        check('sibling_square', (u*u, v*v) == (1, 0))
        check('switch_or_constant', any(a != b for a,b in zip(w,w[1:])) == (len(set(w)) > 1))
for group, number in sorted(counts.items()):
    print(group, number)
print('PASS', sum(counts.values()))
