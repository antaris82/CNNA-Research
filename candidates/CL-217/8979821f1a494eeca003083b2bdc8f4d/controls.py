from fractions import Fraction as F
total = 0
for q in range(2, 66):
    k = 2*F(q-1, q**3)-1
    v = 1-k*k
    x, y = (k, F(1)), (k, F(-1))
    e = lambda r: r[0]**2+v*r[1]**2
    assert e(x) == e(y) == 1 and x[0] == y[0] != 0
    d0, d1 = F(0), v*2
    step = lambda r: (k*r[0]+v*r[1], -r[0]+k*r[1])
    for n in range(1, 65):
        x, y = step(x), step(y)
        assert e(x) == e(y) == 1
        assert x[0]-y[0] == d1
        assert x[0]**2 != y[0]**2
        if n == 1:
            assert x[0]**2-y[0]**2 == 4*k*k*(1-k*k)
        d0, d1 = d1, 2*k*d1-d0
        total += 1
k = F(-1, 2)
step = lambda r: (k*r[0]+(1-k*k)*r[1], -r[0]+k*r[1])
assert all(step(step(step(r))) == r for r in [(F(1), F(0)), (F(0), F(1))])
print(f'{total} rational arity/stride pairs checked, with exact norm and recurrence identities.')
print('Boundary control: k=-1/2 outside adjacent family gives W^3=I on both coordinate axes.')
