from fractions import Fraction as Q

modes = 0
for m in range(1, 101):
    for j in range(m + 1):
        a = Q((j + 1) * (m - j), m)
        prev = Q(j * (m - j + 1), m)
        h = a + prev
        assert h == 1 + Q(2*j*(m-j), m)
        assert 1 + 2*j - h == Q(2*j*j, m)
        assert h >= 1 and (h == 1) == (j in (0,m))
        modes += 1
ledgers = 0
for a in range(-10, 11):
    for b in range(-10, 11):
        for c in range(-10, 11):
            gap = 2 * a*a + 4*b*b + 6*c*c
            assert gap >= 2 * (a*a+b*b+c*c)
            assert (gap == 0) == (a == b == c == 0)
            ledgers += 1
print(f'{modes} exact taper levels; {ledgers} finite coefficient ledgers: PASS')
