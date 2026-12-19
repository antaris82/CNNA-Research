from fractions import Fraction as Q
from itertools import permutations

checked = 0
for P in range(2,91):
    gap = Q(P-1,P**3)
    v = [1]*P
    assert P*gap == Q(P-1,P**2) and gap/(P*gap) == Q(1,P)
    for i in range(P):
        w = [a if i==j else -a for j,a in enumerate(v)]
        overlap = sum(w)*gap
        assert overlap == (2-P)*gap and overlap/(P*gap) == Q(2,P)-1
        assert w != v and w != [-a for a in v]
        checked += 1
words = 0
for P in range(2,8):
    for order in permutations(range(P)):
        x = [1]*P
        for i in order:
            x = [a if i==j else -a for j,a in enumerate(x)]
        x = [-a for a in x]  # the base sees zero on the constant collective lift
        assert x == [(-1)**P]*P
        words += 1
print(f'{checked} single-step checks and {words} order/parity checks: PASS')
