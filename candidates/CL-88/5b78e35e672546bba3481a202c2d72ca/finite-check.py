from fractions import Fraction as Q
from itertools import product


def words(q, n):
    return product(range(q), repeat=n)


cases = 0
for q in range(2, 6):
    r = Q(1, q + 1)
    for n in range(5):
        d = (q - 1) * sum(1 for _ in words(q, n))
        assert d == (q - 1) * q**n
        assert d * Q(1, q)**n == q - 1
        assert d * Q(1, (q - 1)*q**n) == 1
    for m in range(3):
        for u in words(q, m):
            for l in range(3):
                for v in words(q, l):
                    for step in (r, Q(1, q)):
                        moment = step**len(u) if u == v else 0
                        summed = sum(step**(len(u)+1)
                                     for j in range(q) if u+(j,) == v+(j,))
                        assert summed == q*step*moment
                        if step == Q(1, q):
                            assert summed == moment
                        else:
                            assert 1-q*step > 0
                        cases += 1
print(f'{cases} exact rational word-moment and refinement fixtures passed (q=2..5).')
print('Finite reference checks; not an operator/limit or physical-temperature proof.')
