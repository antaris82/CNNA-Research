from fractions import Fraction as F

n = 0
for denominator in range(1, 41):
    for numerator in range(denominator):
        s = F(numerator, denominator)
        for m in range(1, 13):
            t = s**m
            q = (1 - s) / (1 - t)
            flag_energy = 3 - q
            assert 0 < q <= 1
            assert 2 <= flag_energy < 3
            assert q + flag_energy == 3 and q * t + flag_energy == 2 + s
            assert q == 1 / sum(s**i for i in range(m))
            assert 2 * F(8, 9) * q * (1 - t) == F(8, 9) * 2 * (1 - s)
            assert F(8, 9) * q < q
            n += 1
print(f"{n} exact rational checks of Gram equality and strict one-cross gap")

P = ((F(1), F(0)), (F(0), F(0)))
Q = ((F(1, 10), F(3, 10)), (F(3, 10), F(9, 10)))
I = ((F(1), F(0)), (F(0), F(1)))

def apply(a, x):
    return tuple(sum(u * v for u, v in zip(row, x)) for row in a)

def reflection(a):
    return tuple(tuple(2 * a[i][j] - I[i][j] for j in range(2)) for i in range(2))

for A in (P, Q):
    assert all(apply(A, apply(A, e)) == apply(A, e) for e in I)

x = (F(0), F(1))
assert apply(P, x) == (0, 0)
w = x
visible = []
for _ in range(2):
    w = apply(reflection(P), apply(reflection(Q), w))
    visible.append(apply(P, w)[0]**2)
assert visible == [F(9, 25), F(576, 625)]
assert visible[0] <= F(8, 9) < visible[1]
print("Exact comparison plane: one crossing 9/25, two crossings 576/625 > 8/9; not an Omega cut realization")
