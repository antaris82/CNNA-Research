"""Cross-check the reduced dynamics and the field coordinates with exact fractions."""
from fractions import Fraction as Q


def check(ok):
    if not ok:
        raise ArithmeticError("failed comparison")


def fields(r, l):
    return [x+y for x, y in zip(r, l)], [x-y for x, y in zip(r, l)]


def interval_energy(u, r, v, k, e, m, j):
    return k*u*u+r*r+v*v+sum((x*x+y*y)/2 for x, y in zip(e[:j+1], m[:j+1]))


cases = faces = interior = pulses = 0
for width in (2, 3, 4, 5, 7, 11, 23, 41):
    w = Q(1, width)
    gap = w*w*(1-w)
    a = 1-8*gap*(1-gap)
    k = 16*gap*(1-gap)*(1-2*gap)**2
    check(a*a+k == 1)
    for driven in (False, True):
        for sign in (-1, 1):
            cases += 1
            u, r, v = Q(sign), sign*a, Q(int(driven), 3)
            out = [Q((7*j+2)%11-5, 7) for j in range(19)]
            inc = [Q(((5*j+1)%7-3)*int(driven), 9) for j in range(19)]
            e, m = fields(out, inc)
            history = []
            for n in range(16):
                d = a*u-r
                up, rp, fresh = a*d-v, k*u+a*r, k*d+a*v
                op, ip = [fresh]+out[:-1], inc[1:]+[Q(0)]
                en, mn = fields(op, ip)
                for j in range(18):
                    flux = out[j]**2-inc[j+1]**2
                    before = interval_energy(u, r, v, k, e, m, j)
                    after = interval_energy(up, rp, inc[0], k, en, mn, j)
                    check(before == after + flux)
                    faces += 1
                    if j:
                        left = e[j-1]+m[j-1]
                        right = e[j+1]-m[j+1]
                        check(2*en[j] == left+right and 2*mn[j] == left-right)
                        interior += 1
                history.insert(0, fresh)
                for j, f in enumerate(history):
                    check(op[j] == f)
                    if not driven:
                        check(en[j] == mn[j] == f)
                    pulses += 1
                if not driven and n == 0:
                    check(fresh == 0 and rp == sign)
                if not driven and n == 1:
                    check(fresh == -sign*k and rp == sign*a)
                u, r, v, out, inc, e, m = up, rp, inc[0], op, ip, en, mn
print("PASS", cases, "traces,", faces, "interval balances,", interior,
      "coupled updates,", pulses, "pulse samples")


def scatter(a, k, state, reverse):
    u, x, y = state
    if reverse:
        x, y = y, x
    v, x = a*u-k*x, u+a*x
    v, y = a*v-k*y, v+a*y
    if reverse:
        x, y = y, x
    return (v, x, y)


def power(k, state):
    u, x, y = state
    return u*u+k*(x*x+y*y)


def determinant(x, y):
    return x[0]*y[1]-x[1]*y[0]


def history(a, k, orders):
    v, samples = Q(1), []
    for order in orders:
        v, x, y = scatter(a, k, (v, Q(0), Q(0)), order)
        samples.append((x, y))
        check(v*v+k*sum(i*i+j*j for i, j in samples) == 1)
    return samples, v


def eta(u, v):
    return u[0]*v[0]-sum(x*y for x, y in zip(u[1:], v[1:]))


def axial(a, d, x):
    return (a*x[0]+d*x[1], d*x[0]+a*x[1], x[2], x[3])


def coeffs(v):
    u, w, x, y = v
    return ((u+x, w+y), (u-x, w-y))


from itertools import product
ordered = seeds = boosts = 0
for width in range(2, 45):
    w = Q(1, width)
    gap = w*w*(1-w)
    a = 1-8*gap*(1-gap)
    k = 1-a*a
    for order in product((False, True), repeat=5):
        seq, rem = history(a, k, order)
        check(rem == a**10)
        value = k*determinant(*seq[:2])
        check(value == (int(order[1])-int(order[0]))*a*a*k*k)
        check(value == 0 if order[0] == order[1] else value != 0)
        ordered += 1
    for i, j in product(range(-3,4), repeat=2):
        x, y = Q(i, 3), Q(j, 2)
        seed = (k*(x+a*y), a*x-k*y, a*y)
        check(scatter(a, k, seed, False) == (0, x, y))
        check(power(k, seed) == k*(x*x+y*y))
        seeds += 1
for t in range(1, 21):
    r = Q(t, 7)
    a, d = (r+1/r)/2, (r-1/r)/2
    for u,v in product(range(-3,4),repeat=2):
        z = (u+v, u-v, Q(u, 5), Q(v, 7))
        k = (1, 1, 0, 0)
        check(eta(z, z) == eta(axial(a,d,z), axial(a,d,z)))
        check(axial(a,d,k) == (r,r,0,0))
        w = (t,t,u,v)
        check(eta(k, w) == 0 and axial(a,d,w)[2:] == (u,v))
        avg, detail = coeffs((u,v,-u,-v))
        check(avg == (0,0) and detail == (2*u,2*v))
        check(Q(sum(x*x for x in avg+detail), 2) == 2*(u*u+v*v))
        boosts += 1
print("PASS", ordered, "ordered five-step traces,", seeds, "two-slot inverse preparations,",
      boosts, "boost and detail cases")
