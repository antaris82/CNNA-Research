"""Exact controls for GF_FEEDBACK.md. Python 3, no dependencies."""
from fractions import Fraction as F
from collections import Counter
from itertools import permutations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def mm(A, B):
    cols = list(zip(*B))
    return [[dot(row, col) for col in cols] for row in A]


def twice_D(edges):
    A = [[0]*9 for _ in range(9)]
    for i, j in edges:
        A[i][i] += 1
        A[j][j] += 1
        A[i][j] -= 1
        A[j][i] -= 1
    return A


def swap(z, edges):
    y = list(z)
    for i, j in edges:
        y[i], y[j] = z[j], z[i]
    return y


def compressed(z, edges):
    return [(1-a)*x+a*y for x, y in zip(z, swap(z, edges))]


def differences(v):
    return (v[0]-v[1], v[1]-v[2])


def decode(initial, final):
    # The read contains only two differences at each end.
    u = [initial[0]+initial[1], initial[1], 0]
    return [h for h in perms if differences([u[h.index(i)] for i in range(3)]) == final]


a = F(8, 9)
perms = list(permutations(range(3)))
counts = Counter()
r = [2, 1, 3, 5, 8, 13, 21, 34, 55]
v = [17, -4, 9, -15, 2, 31, 33, -2, -7]
u = [-1, 0, 1] + [0]*6
K = [[9*int(i == j)-1 for j in range(9)] for i in range(9)]
# G = E* P E = a*(I-11^T/9), so 81 G = 8 K.
G = [[8*x for x in row] for row in K]
trace = lambda M: sum(M[i][i] for i in range(len(M)))
for f, g, k in product(perms, repeat=3):
    links = [[(3*b+i, 3*((b+1) % 3)+p[i]) for i in range(3)]
             for b, p in enumerate((f, g, k))]
    h = tuple(k[g[f[i]]] for i in range(3))
    fixed = sum(i == j for i, j in enumerate(h))
    counts[fixed] += 1
    assert sum(r[i]+r[j] for L in links for i, j in L) == 2*sum(r)
    assert sum(v[i]-v[j] for L in links for i, j in L) == 0
    assert all(sum(v[i]-v[j] for i, j in L) ==
               sum(v[3*b:3*b+3])-sum(v[3*((b+1)%3):3*((b+1)%3)+3])
               for b, L in enumerate(links))
    A, B, C = map(twice_D, links)
    T = mm(C, mm(B, A))
    assert trace(T) == -fixed
    assert all(T[i][j] == -int(i == h[j]) for i, j in product(range(3), repeat=2))
    assert trace(mm(G, T)) == -72*fixed
    assert trace(mm(mm(G, C), mm(mm(G, B), mm(G, A)))) == -(72**3)*fixed
    assert mm(A, mm(B, C)) == list(map(list, zip(*T)))
    seen = v[:]
    exact, reset = u[:], u[:]
    for L in links:
        seen, exact, reset = swap(seen, L), swap(exact, L), compressed(reset, L)
    assert decode(differences(v), differences(seen)) == [h]
    hu = [u[h.index(i)] for i in range(3)]
    assert exact == hu+[0]*6
    assert reset[:3] == [(1-a)**2*u[i]+a**3*hu[i] for i in range(3)]
    assert [dot(row, u) for row in T[:3]] == [-x for x in hu]
assert counts == {3: 36, 1: 108, 0: 72}
assert len(decode((0, 0), (0, 0))) == 6 and len(decode((0, 1), (0, 1))) == 2
print("class counts by fixed labels", sorted(counts.items()))
print("216 triples passed cost, bias, projection, trace, swap and signed decoding checks")
print("tie controls 6 and 2 compatible permutations")


def turn(t):
    return ((1-t*t)/(1+t*t), 2*t/(1+t*t))


def mul(u, v):
    x, y = u
    w, z = v
    return (x*w-y*z, x*z+y*w)


def binary_power(z, n):
    t = (F(1), F(0))
    while n:
        if n & 1:
            t = mul(t, z)
        n //= 2
        if n:
            z = mul(z, z)
    return t


one = (F(1), F(0))
quarter = (F(0), F(1))
first = F(0)
pos = one
alt = one
for band in range(1, 12):
    N = 2**band
    t = F(1, N*(band+1))
    first += F(N*(3*N-1), 2)*t*t
    assert first < 2 and t*t <= F(1, N*N)
    pos = mul(pos, binary_power(turn(t), N))
    alt = mul(alt, binary_power(mul(turn(t), turn(-t)), N//2))
    assert alt == one and dot(pos, pos) == 1
    assert 0 < turn(t)[1]**2 <= 4*t*t
assert pos != alt
print("11 dyadic bands, 4094 inlet samples per preparation, common partial first cost", first)
for j in range(1, 20):
    for sign in (-1, 1):
        for den in range(1, 7):
            t = F(sign*j, den)
            assert mul(turn(t), turn(-t)) == one
            assert dot(turn(t), turn(t)) == 1

for start in (0, 7, 37):
    for length in (1, 2, 3, 9, 17, 40):
        for w in ([1]*length, [i+1 for i in range(start, start+length)],
                  [1+((7*i+2)**2 % 23) for i in range(start, start+length)]):
            R = sum(F(1, x) for x in w)
            price = t = F(0)
            z = one
            for x in w:
                delta = F(1, x)/R
                step = delta/(1+t*(t+delta))
                price += x*step*step
                z = mul(turn(step), z)
                t += delta
                assert z == turn(t)
            assert t == 1 and z == quarter and F(1, 2) <= price*R <= 1
print("54 exact nonuniform quarter-turn block tests passed")
print("All finite controls passed. Infinite statements require the arguments in GF_FEEDBACK.md.")
