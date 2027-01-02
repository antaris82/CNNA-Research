# Own exact check of Joint.lean (432922b8). Written from the Lean definitions, no author script used.
from fractions import Fraction as Q
from itertools import combinations, product
E, L, M, LM = 'empty', 'light', 'matter', 'loaded'
SL = [E, L, M, LM]
def turn(k): k = Q(k); d = 1 + k*k; return (1 - k*k)/d, 2*k/d
def upd(f, a, b, k):
    c, s = turn(k); g = dict(f); g[a] = c*f[a] - s*f[b]; g[b] = s*f[a] + c*f[b]; return g
left = {b: ((L, b), (M, b)) for b in SL}
right = {a: ((a, L), (a, M)) for a in SL}
split = {E: ((L, E), (E, L)), L: ((LM, E), (M, L)), M: ((L, M), (E, LM)), LM: ((LM, M), (M, LM))}
def sweep(f, g, k):
    for i in SL: f = upd(f, *g[i], k)
    return f
def step(f, k, a, b): return sweep(sweep(sweep(f, split, k), left, a), right, b)
# one-particle step on the chain AM < AL < BL < BM
CH = [('A', 'M'), ('A', 'L'), ('B', 'L'), ('B', 'M')]
def one(v, k, a, b):
    am, al, bl, bm = v
    c, s = turn(k); al, bl = c*al - s*bl, s*al + c*bl
    c, s = turn(a); al, am = c*al - s*am, s*al + c*am
    c, s = turn(b); bl, bm = c*bl - s*bm, s*bl + c*bm
    return [am, al, bl, bm]
def label(S):
    def sl(x):
        m, l = (x, 'M') in S, (x, 'L') in S
        return LM if m and l else M if m else L if l else E
    return sl('A'), sl('B')
def det(m):
    if not m: return Q(1)
    return sum((-1)**j * m[0][j] * det([r[:j] + r[j+1:] for r in m[1:]]) for j in range(len(m)))
vals = [Q(0), Q(1), Q(1, 2), Q(-2, 3), Q(3)]
subs = [c for n in range(5) for c in combinations(range(4), n)]
lab = {c: label({CH[i] for i in c}) for c in subs}
n = bad = 0
for k, a, b in product(vals, repeat=3):
    U = [one([Q(int(i == j)) for i in range(4)], k, a, b) for j in range(4)]   # U[j] = image of mode j
    for c in subs:
        f = {(i, j): Q(0) for i in SL for j in SL}; f[lab[c]] = Q(1)
        g = step(f, k, a, b)
        for d in subs:
            want = det([[U[j][i] for i in d] for j in c]) if len(c) == len(d) else Q(0)
            n += 1; bad += g[lab[d]] != want
print('16x16 step = exterior powers of the 4x4 step: entries', n, 'mismatches', bad)
# two inputs: counted in the table, in the exterior square, and in the symmetric square
for k in [Q(1, 2), Q(2), Q(3, 7)]:
    f = {(i, j): Q(0) for i in SL for j in SL}; f[(L, L)] = Q(1); g = step(f, k, 1, 1)
    x = one([0, Q(1), 0, 0], k, 1, 1); y = one([0, 0, Q(1), 0], k, 1, 1)
    c, s = turn(k)
    print('k', k, 'table', g[(M, M)], 'antisym', x[0]*y[3] - x[3]*y[0], 'sym', x[0]*y[3] + x[3]*y[0], 'c2-s2', c*c - s*s,
          'same input twice: antisym', x[0]*x[3] - x[3]*x[0], 'product', x[0]*x[3])
# return orbit (reported by Dot) and a one-way line behind each material mode
f = {(i, j): Q(0) for i in SL for j in SL}; f[(L, E)] = Q(1); tr = []
for _ in range(4): f = step(f, 1, 1, 1); tr.append({p: str(v) for p, v in f.items() if v})
print('closed apparatus', tr)
def line(k, a, b, steps):
    v = [Q(0), Q(1), Q(0), Q(0)]; A, B = [], []; hist = []
    for _ in range(steps):
        v = one(v, k, a, b); A, B = [v[0]] + A, [v[3]] + B; v = [Q(0), v[1], v[2], Q(0)]
        hist.append((sum(x*x for x in A), sum(x*x for x in B)))
    return hist, sum(x*x for x in v)
for p in [(1, 1, 1), (Q(1, 2), 1, 1), (Q(1, 2), Q(1, 3), Q(2, 3))]:
    h, r = line(*p, 6)
    mono = all(h[i][j] <= h[i+1][j] for i in range(5) for j in (0, 1))
    print('with lines', tuple(map(str, p)), 'weights A,B after 6:', *(float(z) for z in h[-1]), 'rest', float(r), 'total one', sum(h[-1]) + r == 1, 'monotone', mono)
