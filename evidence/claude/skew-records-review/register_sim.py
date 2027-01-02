# Own exact check for Wave.lean (8c57c8c2) and of the same apparatus with linear, position-controlled records.
from fractions import Fraction as Q
from itertools import product
def turn(t): t = Q(t); d = 1 + t*t; return (1 - t*t)/d, 2*t/d
def rot(t, x, y): c, s = turn(t); return c*x - s*y, s*x + c*y
def wave(v, k, d, lin=True):                       # v: L[2], line[2] (lists), cell[2], sig[2]
    L, R, E, S = list(v[0]), [list(r) for r in v[1]], list(v[2]), list(v[3])
    L = list(rot(k, *L))
    for a in (0, 1):
        R[a] = [Q(0)] + R[a]; L[a], R[a][0] = rot(d[a], L[a], Q(0))
    for a in (0, 1): E[a], S[a] = rot(R[a][0], E[a], S[a])
    return L, R, E, S
def start(l, e=(1, 1)): return [list(map(Q, l)), [[], []], list(map(Q, e)), [Q(0), Q(0)]]
def energy(v): return sum(x*x for p in (v[0], v[1][0], v[1][1], v[2], v[3]) for x in p)
print('--- Wave, both preparations')
v = wave(start((1, 0)), 2, (1, 1)); print('k=2 matched: signals', *v[3], 'energy', energy(v))
v1 = wave(start((1, 0)), 1, (1, 2)); v2 = wave(v1, 1, (1, 2))
print('delayed: step 1 signals', *v1[3], 'light', *v1[0], '| step 2 signals', *v2[3], 'B line', *v2[1][1], 'energy', energy(v2))
print("--- powered map without splitter: signals for input on A, on B, on both")
f = lambda l: wave(start(l), 0, (1, 1))[3]
print('A only', *f((Q(3, 5), 0)), '| B only', *f((0, Q(4, 5))), '| both', *f((Q(3, 5), Q(4, 5))))
def conf(st, k, d):                                 # st[(pos, markA, markB)] = amplitude
    out = {}
    def add(key, x):
        if x: out[key] = out.get(key, 0) + x
    for m in product((0, 1), repeat=2):
        la, lb = st.get((('L', 0), *m), Q(0)), st.get((('L', 1), *m), Q(0))
        la, lb = rot(k, la, lb)
        for a, l in ((0, la), (1, lb)):
            l, r = rot(d[a], l, Q(0)); add((('L', a), *m), l)
            w = (1 - m[0], m[1]) if a == 0 else (m[0], 1 - m[1]); add(((a, 0), *w), r)
    for ((p, n), *m), x in st.items():
        if p != 'L': add(((p, n + 1), *m), x)
    return out
def weights(st):
    w = {}
    for (_, a, b), x in st.items(): w[(a, b)] = w.get((a, b), 0) + x*x
    return [w.get(m, Q(0)) for m in ((0, 0), (1, 0), (0, 1), (1, 1))]
print('--- same apparatus, records written by position: weights idle, A only, B only, both')
for k, d in ((2, (1, 1)), (1, (1, 2))):
    st = {(('L', 0), 0, 0): Q(1)}
    for i in (1, 2, 3): st = conf(st, k, d); print('k', k, 'd', d, 'step', i, *weights(st))
vals = [Q(0), Q(1), Q(1, 2), Q(2), Q(-2, 3), Q(3)]; n = bad = mono = 0
for k, a, b in product(vals, repeat=3):
    st = {(('L', 0), 0, 0): Q(1)}; old = [Q(1), Q(0), Q(0), Q(0)]
    for _ in range(6):
        st = conf(st, k, (a, b)); w = weights(st); n += 1
        bad += w[3] != 0 or sum(w) != 1; mono += w[1] < old[1] or w[2] < old[2]; old = w
print('steps', n, 'double or lost weight', bad, 'decreasing records', mono)
st = conf({(('L', 0), 0, 1): Q(1)}, 0, (1, 1)); print('B already recorded, excitation at A:', *weights(st))
