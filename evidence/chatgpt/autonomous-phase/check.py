from fractions import Fraction as F

c, d = F(-3, 4), F(7, 32)
a, u = c*d, d*(1+2*d)
assert c*c + 2*d == 1

def run(t, pulse):
    total = a*a + pulse*pulse + d*t*t/2
    initial = total
    rows = []
    for x, y in [(a, pulse), (0, 0)]:
        e0, t = c*x+d*t, -2*x+c*t
        e1, t = c*y+d*t, -2*y+c*t
        left, right = (e1+e0)**2/2, (e1-e0)**2/2
        assert total == left+right+d*t*t/2
        rows.append((left, right, t))
        total = d*t*t/2
    return initial, rows

for t, expected, late in [
    (c, (F(441,131072), 0, F(-83,64)), F(16540489,134217728)),
    (-c, (0, F(21609,131072), F(-29,64)), F(41209,134217728)),
]:
    energy, (first, second) = run(t,u)
    assert energy == F(49105,262144)
    assert first == expected
    assert second[1 if t==c else 0] == late
    assert min(second[:2]) > 0
    print(t, energy, *first, *second)
    for delta in [F(1,2**20), F(-1,2**20)]:
        assert min(run(t,u+delta)[1][0][:2]) > 0
assert min(run(0,u)[1][0][:2]) > 0
print("Exact checks passed")
