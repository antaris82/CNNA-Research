"""Finite exact comparison in rational coordinates u = beta*x, r = y."""
from fractions import Fraction as Q
from itertools import product


def check(ok):
    if not ok:
        raise ArithmeticError("exact comparison failed")


def trial(a, k, x, y):
    d = a*x-y
    return a*d, k*x+a*y, k*d


def energy(k, x, y):
    return k*x*x + y*y


def form(a, k, x, y):
    return (1+a)*k*x*x + a*k*x*y + a*(1+a)*y*y


def capture(a, k, inputs):
    x = Q(1)
    out = []
    for t in inputs[:3]:
        x, newest = a*x-t, k*x+a*t
        out.insert(0, newest)
    return x, out, inputs[3]


pairs = windows = 0
for width in range(2, 45):
    v = Q(1, width)
    gap = v*v*(1-v)
    a = 1-8*gap*(1-gap)
    k = 16*gap*(1-gap)*(1-2*gap)**2
    check(a*a+k == 1 and 0 < k < 1 and 0 < a < 1)
    for i, j in product(range(-4, 5), repeat=2):
        x, y = Q(i, 3), Q(j, 5)
        u, r, first = trial(a, k, x, y)
        _, _, second = trial(a, k, u, r)
        total = energy(k, x, y)
        check(energy(k, u, r)+first**2 == total)
        check(form(a, k, u, r) == a*form(a, k, x, y))
        check(a*total <= 2*form(a, k, x, y))
        check(2*(first**2+second**2) >= k*k*total)
        check((first == second == 0) == (total == 0))
        windows += 1
    for last in (Q(1), Q(-1)):
        quiet = (Q(0), a*a, Q(0), last)
        live = (Q(0), a*a, last, Q(0))
        full = k+sum(t*t for t in live)
        check(full == k+sum(t*t for t in quiet))
        for inputs, active in ((quiet, False), (live, True)):
            x, slots, parked = capture(a, k, inputs)
            y = slots[0]
            check(slots[1:] == [a, k])
            check(energy(k,x,y) == int(active))
            saved = parked**2+sum(t*t for t in slots[1:])
            paid = 0
            for _ in range(16):
                check(saved+energy(k,x,y)+paid == full)
                x, y, f = trial(a,k,x,y)
                paid += f*f
                _, _, g = trial(a,k,x,y)
                check((f*f+g*g > 0) == active)
            check(saved+energy(k,x,y)+paid == full)
        pairs += 1
print("PASS", windows, "two-step windows and", pairs, "matched source pairs over 16 rounds")
