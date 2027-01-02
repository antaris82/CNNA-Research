# Own exact check for Resonant.lean and Fresh.lean (e5c1d79f); no author script used.
from fractions import Fraction as Q
# middle mode: plane spanned by x and W x, |x|=1, <x,Wx> = c = 2l-1, l = 1/8
def run(l, steps):
    c = 2*Q(l) - 1                                  # cosine of the rotation angle
    ip = lambda a, b: a[0]*b[0] + a[1]*b[1] + c*(a[0]*b[1] + a[1]*b[0])
    W = lambda a: (-a[1], a[0] + 2*c*a[1]); V = lambda a: (a[1] + 2*c*a[0], -a[0])
    E = lambda a: ip(a, tuple(2*a[i] + W(a)[i] + V(a)[i] for i in (0, 1)))
    u = v = (Q(1), Q(0)); out = []
    for _ in range(steps):
        u, v = W(u), V(v); L = tuple(a + b for a, b in zip(u, v)); M = tuple(a - b for a, b in zip(u, v))
        assert E(L) + E(M) == 4*E((Q(1), Q(0))) and ip(L, L) + ip(M, M) == 4
        out.append(ip(M, M)/4)
    return out
r = run(Q(1, 8), 8)
print('no removal, l=1/8:', *r, '| decimals', [round(float(z), 4) for z in r])
print('endpoints:', *run(0, 3), '|', *run(1, 3))
w, d = Q(1), []
for _ in range(5): d.append(w*Q(7, 16)); w *= Q(9, 16)
print('removal after every step:', *d, '| sum', sum(d), 'left', w)
print('sum without removal after 5 steps', sum(r[:5]), float(sum(r[:5])))
def lam(P, K, k): return Q(K - P)*(1 - Q(1, P)**(2*k))/((P + 1)*(K - 1))
for P, K, k in ((2, 3, 1), (2, 3, 2), (2, 4, 1), (3, 4, 1), (2, 5, 1)):
    l = lam(P, K, k); print('regions', P, K, 'depth', k, 'l', l, 'level 4l', 4*l, 'first share 4l(1-l)', 4*l*(1 - l), round(float(4*l*(1 - l)), 4))
