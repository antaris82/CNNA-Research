from fractions import Fraction
from itertools import product

for q in (4,8):
    H = [[(-1)**((i&j).bit_count()) for j in range(q)] for i in range(q)]
    assert all(H[i][j]==H[j][i] for i,j in product(range(q),repeat=2))
    assert all(sum(H[i][k]*H[k][j] for k in range(q))==q*(i==j)
               for i,j in product(range(q),repeat=2))
    for j in range(q):
        y=[H[i][j] if j else 0 for i in range(q)]
        assert sum(y)==0
        assert Fraction(j==0)+Fraction(q-1,q)*sum(t*t for t in y)==(1 if j==0 else q-1)
    print(f"q={q}: {q*q} transpose/product entries, {q} balanced Gram checks")
for p in (3,7):
    assert p % 4 == 3
    for m,n in product(range(4),repeat=2):
        if (m*m-p*n*n) % 4 == 0:
            assert m%2 == n%2 == 0
print("Both nonsquare residue descents independently checked mod 4.")
