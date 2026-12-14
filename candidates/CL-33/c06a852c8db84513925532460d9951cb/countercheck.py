from fractions import Fraction as Q
from itertools import product

cases = 0
for q in range(2, 13):
    for n in range(1, 49):
        size = q**n
        weights = [(1, Q(1))] + [
            ((q-1)*q**(n-k-1), (Q(k)-Q(1,q-1))/n) for k in range(n)
        ]
        assert sum(m for m, _ in weights) == size
        assert sum(m*v for m, v in weights) == 0
        norm2 = sum(m*v*v for m, v in weights)/size
        by_level = [Q(1,n*n*(q-1)*q**k) for k in range(n)]
        assert norm2 == sum(by_level)
        energy = sum(w*(q-1)*q**k for k,w in enumerate(by_level))
        assert energy == Q(1,n)
        assert norm2+energy <= Q(2,n)
        if q <= 4 and n <= 6:
            for word in product(range(q),repeat=n):
                pieces = [
                    (Q(1) if word[i] == 0 else -Q(1,q-1)) if all(x == 0 for x in word[:i]) else Q(0)
                    for i in range(n)
                ]
                k = next((i for i,c in enumerate(word) if c),n)
                assert sum(pieces)/n == (Q(1) if k == n else (Q(k)-Q(1,q-1))/n)
        cases += 1
print(f"{cases} exact arity/depth controls passed")
