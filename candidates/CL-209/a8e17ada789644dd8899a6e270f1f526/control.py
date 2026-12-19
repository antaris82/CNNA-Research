from fractions import Fraction as Q


def sq(x):
    return sum(a * a for a in x)


def rotate(t, v):
    c, s = (1 - t*t) / (1 + t*t), 2*t / (1 + t*t)
    a, b = v
    return c*a-s*b, s*a+c*b


checks = 0
for m in range(1, 17):
    ts = [Q(1, j + 2) for j in range(m)]
    d = max(4*t*t / (1+t*t) for t in ts)
    for k in range(64):
        v = [(Q((k + 3*j) % 17 - 8, 17), Q((k*j+5) % 13 - 6, 13))
             for j in range(m)]
        remainder = (Q(k % 5 - 2, 3), Q(3, 5))
        diffs = [tuple(a-b for a, b in zip(rotate(t, x), x)) for t, x in zip(ts,v)]
        assert all(sq(dx) == (4*t*t/(1+t*t))*sq(x) for dx,t,x in zip(diffs,ts,v))
        global_error = sq([e for dx in diffs for e in dx] + [Q(0), Q(0)])
        assert global_error == sum(map(sq, diffs))
        assert global_error <= d * (sum(map(sq, v)) + sq(remainder))
        checks += 1
for d in range(2, 65):
    a = (Q(1, d), Q(0))
    assert sq([x+x for x in a]) == 4*sq(a) > 2*sq(a)
    for n in range(8):
        r = (Q(1, d), Q(n+1, 9))
        r2 = tuple((-1)**n*x for x in r)
        assert sq([a-b for a, b in zip(r2,r)]) == (4*sq(r) if n % 2 else 0)
print(f"PASS: {checks} exact rational direct-sum controls; 63 overlap and 504 parity controls.")
