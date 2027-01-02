# Own exact check for Traces.lean (347e2ee5), plus a counting record that uses one translation only.
from fractions import Fraction as Q
from itertools import product
import random
random.seed(7)
def turn(t): t = Q(t); d = 1 + t*t; return (1 - t*t)/d, 2*t/d
def rot(t, x, y): c, s = turn(t); return c*x - s*y, s*x + c*y
# one linear vector: dict key -> amplitude, keys ('L',a) light, ('V',a,n) incoming rail, ('R',a,n) outgoing rail
def tick(v, k, d):
    g = lambda q: v.get(q, Q(0)); w = {}
    l = list(rot(k, g(('L', 0)), g(('L', 1))))
    for key, x in v.items():
        if key[0] == 'R': w[('R', key[1], key[2] + 1)] = x
        if key[0] == 'V' and key[2] > 0: w[('V', key[1], key[2] - 1)] = x
    for a in (0, 1): w[('L', a)], w[('R', a, 0)] = rot(d[a], l[a], g(('V', a, 0)))
    return {q: x for q, x in w.items() if x}
wt = lambda v: sum((x*x for x in v.values()), Q(0))
def toggled(X, k, d):                              # X[r], r = bits (A, B)
    Y = {r: tick(X[r], k, d) for r in X}
    for a in (0, 1):
        m = ('R', a, 0); flip = lambda r: (r[0] ^ (a == 0), r[1] ^ (a == 1))
        new = {r: Y[flip(r)].get(m, Q(0)) for r in Y}
        for r in Y: Y[r] = {**Y[r], m: new[r]}
    return Y
def counted(C, k, d):                              # C[c] = vector with c records; a mouth amplitude moves to c+1
    Y = {c: tick(v, k, d) for c, v in C.items()}; out = {c: {} for c in range(max(Y) + 2)}
    for c, v in Y.items():
        for key, x in v.items(): out[c + (key[0] == 'R' and key[2] == 0)][key] = x
    return {c: v for c, v in out.items() if v}
bits = list(product((0, 1), repeat=2))
vals = [Q(0), Q(1), Q(1, 2), Q(2), Q(-2, 3), Q(3)]; n = bad = 0
for k, a, b in product(vals, repeat=3):
    rnd = lambda: Q(random.randint(-3, 3), random.randint(1, 4))
    x = {('L', 0): rnd(), ('L', 1): rnd(), **{('V', i, j): rnd() for i in (0, 1) for j in range(3)}}
    X = {r: {} for r in bits}; X[(0, 0)] = dict(x); C = {0: dict(x)}; lin = dict(x); acc = [Q(0), Q(0)]
    for _ in range(6):
        X = toggled(X, k, (a, b)); C = counted(C, k, (a, b)); lin = tick(lin, k, (a, b)); n += 1
        for i in (0, 1): acc[i] += lin.get(('R', i, 0), Q(0))**2
        rec = [sum((z*z for q, z in C.get(1, {}).items() if q[:2] == ('R', i)), Q(0)) for i in (0, 1)]
        bad += wt(X[(1, 1)]) != 0 or [wt(X[(1, 0)]), wt(X[(0, 1)])] != acc or sum(map(wt, X.values())) != wt(x)
        bad += any(wt(v) for c, v in C.items() if c > 1) or rec != acc or wt(C.get(1, {})) != sum(acc) or sum(map(wt, C.values())) != wt(x)
print('steps', n, 'failures of either record', bad)
one = {('L', 0): Q(1)}; X = {r: {} for r in bits}; X[(0, 0)] = one; C = {0: one}
for i in (1, 2):
    X = toggled(X, 1, (1, 2)); C = counted(C, 1, (1, 2))
    print('delayed, step', i, 'idle A B both', *(wt(X[r]) for r in ((0, 0), (1, 0), (0, 1), (1, 1))), '| by count', {c: str(wt(v)) for c, v in C.items()})
C = counted({1: {('L', 0): Q(1)}}, 0, (1, 1)); print('one record present, light at A:', {c: str(wt(v)) for c, v in C.items()})
two = {('L', 0): Q(1), ('L', 1): Q(1)}; X = {r: {} for r in bits}; X[(0, 0)] = two; X = toggled(X, 0, (1, 1))
print('two pulses in one vector: A, B, both', wt(X[(1, 0)]), wt(X[(0, 1)]), wt(X[(1, 1)]))
