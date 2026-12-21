"""Finite rational counterchecks from component arrays. No Lean or floating point."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter

counts = Counter()

def check(group, prop):
    if not prop:
        raise ArithmeticError(group)
    counts[group] += 1

def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))

def det(x, y):
    return x[0]*y[1]-x[1]*y[0]

def rot(q, x):
    return (q[0]*x[0]-q[1]*x[1], q[1]*x[0]+q[0]*x[1])

def scale(a, v):
    return tuple(a*b for b in v)

def add(v, w):
    return tuple(x+y for x, y in zip(v, w, strict=True))

def time(z, x):
    a, b = x
    return (add(scale(z[0], a), scale(-z[1], b)), add(scale(z[1], a), scale(z[0], b)))

def build(z, sign, length, amp):
    seq = [((amp, 0), (0, -sign*amp))]
    for _ in range(length-1):
        seq.append(time(z, seq[-1]))
    return list(reversed(seq))

def mass(out):
    return sum(dot(v, v) for v in out)

def signal(q, z, sign, length):
    seq = build(z, sign, length, Q(1))
    out = [v for pair in seq for v in pair] + [(0, 0)]*2
    delay = [(0, 0)]*2 + [rot(q, v) for pair in seq for v in pair]
    values = [mass([scale(Q(1, 2), add(a, scale(t, b))) for a, b in
                    zip(out, delay, strict=True)]) for t in (1, -1)]
    check("energy", sum(values) == 2*length)
    check("contrast", values[0]-values[1] ==
          2*(length-1)*(q[0]*z[0]-sign*q[1]*z[1]))
    return values[0]-values[1]

def real(z, sign, u, v, length):
    seq = build(z, sign, length, Q(1, 2))
    (x, xi), (y, yi), (w, _) = seq[:3]
    check("area", det(y, x) == sign*z[1]*Q(1, 4))
    a, b = dot(u, y)+dot(v, w), dot(u, x)+dot(v, y)
    power = b*b+(dot(u, xi)+dot(v, yi))**2
    estimator = dot(y, y)*(a*a+b*b)-2*dot(y, x)*a*b
    check("self", estimator == Q(1, 4)*z[1]**2*power)
    return estimator

axes = [(Q(1), Q(0)), (Q(0), Q(1)), (Q(-1), Q(0)), (Q(0), Q(-1))]
phases = axes+[(Q(a, c), Q(b, c)) for a, b, c in
               [(3, 4, 5), (3, -4, 5), (-5, 12, 13), (-7, -24, 25)]]
rows = axes + [(0, 0), (1, 1), (-1, 2)]
for q, z, n in product(phases, phases, range(1, 9)):
    vals = [signal(q, z, s, n) for s in (1, -1)]
    check("resolvable", (vals[0] != vals[1]) == (n > 1 and q[1]*z[1] != 0))
for z, u, v, n in product(phases, rows, rows, range(3, 9)):
    a, b = [real(z, s, u, v, n) for s in (1, -1)]
    check("self_resolvable", (a != b) == (det(u, v)*z[1] != 0))
for m in range(1, 65):
    a = Q(1, m+1)
    unit = (Q(1),)+(Q(0),)*m
    balanced = (1-a,)+(a,)*m
    error = add(unit, scale(-1, balanced))
    check("shell", sum(balanced[1:]) == balanced[0] and dot(error, error) == a)
for width in range(2, 11):
    g = Q(width-1, width**3)
    a = 1-8*g*(1-g)
    r = a*a
    beta2 = 16*g*(1-g)*(1-2*g)**2
    check("native", 0 < r < 1 and r+beta2 == 1)
    for flip, start in product([False, True], repeat=2):
        mu = 2*a/(1+r) if flip else Q(1)
        x, y = mu*r, r*r
        volume = (1-x*x)-x*(x-y*x)+y*(x*x-y)
        check("volume", volume == (1-y)*(1-y+2*y*(1-mu**2)) > 0)
        pulses = [scale(r**j, (a, 1) if start ^ (flip and j%2 == 1)
                        else (1, a)) for j in range(16)]
        for m in range(11):
            other = pulses[:m]+[scale(-1, v) for v in pulses[m:]]
            check("squares", all(tuple(t*t for t in u) == tuple(t*t for t in v)
                                  for u, v in zip(pulses, other, strict=True)))
            tail = r**(2*len(pulses))
            check("norm", beta2*mass(other)+tail == 1)
            dist = beta2*mass([add(u,scale(-1,v)) for u, v in
                               zip(pulses, other, strict=True)]) + 4*tail
            check("diameter_witness", dist == 4*r**(2*m))
for k, n in sorted(counts.items()):
    print(k, n)
print("PASS", sum(counts.values()))
