# Own exact check of Occupation.lean (c978fb3d); no author script used.
from fractions import Fraction as Q
from itertools import product
import random
random.seed(11)
def turn(t): t = Q(t); d = 1 + t*t; return (1 - t*t)/d, 2*t/d
def rot(t, x, y): c, s = turn(t); return c*x - s*y, s*x + c*y
def tick(v, k, d):
    g = lambda q: v.get(q, Q(0)); w = {}
    l = list(rot(k, g(('L', 0)), g(('L', 1))))
    for key, x in v.items():
        if key[0] == 'R': w[('R', key[1], key[2] + 1)] = x
        if key[0] == 'V' and key[2] > 0: w[('V', key[1], key[2] - 1)] = x
    for a in (0, 1): w[('L', a)], w[('R', a, 0)] = rot(d[a], l[a], g(('V', a, 0)))
    return w
mass = lambda v, a: sum((x*x for q, x in v.items() if q[:2] == ('R', a)), Q(0))
wt = lambda v: sum((x*x for x in v.values()), Q(0))
vals = [Q(0), Q(1), Q(1, 2), Q(2), Q(-2, 3), Q(3)]; n = bad = 0
for k, a, b in product(vals, repeat=3):
    r = lambda: Q(random.randint(-3, 3), random.randint(1, 4))
    v = {('L', 0): r(), ('L', 1): r(), **{(t, i, j): r() for t in 'VR' for i in (0, 1) for j in range(3)}}
    for _ in range(5):
        w = tick(v, k, (a, b)); n += 1
        bad += wt(w) != wt(v) or any(mass(w, i) != mass(v, i) + w.get(('R', i, 0), Q(0))**2 for i in (0, 1)); v = w
print('outlet balance: steps', n, 'failures', bad)
for k in (2, Q(1, 2), Q(1, 3)):
    x, y = (tick({('L', i): Q(1)}, k, (1, 1)) for i in (0, 1)); u, v = mass(x, 0), mass(y, 0)
    p0, p1, p2 = (1-u)*(1-v), u*(1-v) + (1-u)*v, u*v
    c, s = turn(u + v)
    print('k', k, 'station A: none/one/two', p0, p1, p2, '| mean', u + v, '| signal by mean', s*s, '| per entry', p1, '| at least one', p1 + p2)
v = {('L', 0): Q(1)}; out = []
for _ in range(4): v = tick(v, 0, (Q(1, 2), 1)); out.append((str(v[('L', 0)]**2), str(mass(v, 0))))
print('partial contact 1/2, no splitter: light weight, outlet weight', out)
