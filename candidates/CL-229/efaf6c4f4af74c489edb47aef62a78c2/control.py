from fractions import Fraction as Q
from itertools import product

zero = Q(0)
one = Q(1)
u = (one,zero,zero)
omitted = (zero,zero,one)
points = list(product((Q(-1),Q(-1,3),zero,Q(1,2),one),repeat=3))
checks = 0

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

for q in range(2,34):
    a = 1-Q(1,q)
    d = 1-a*a
    v = (a,one,zero)
    def pair(x,y):
        return x[0]*y[0]+d*x[1]*y[1]+x[2]*y[2]
    def turn(x):
        return sub(x,tuple(2*pair(x,v)*z for z in v))
    def row(x):
        return (-x[0],x[1],-x[2])
    def energy(x):
        return pair(x,x)
    assert energy(sub(turn(u),row(u))) == 4*(2*Q(1,q)-Q(1,q*q))
    checks += 1
    w = omitted
    for _ in range(17):
        assert energy(sub(w,row(omitted))) == 4
        checks += 1
        w = turn(w)
    for x in points:
        y = turn(x)
        assert energy(y) == energy(x)
        assert energy(row(x)) == energy(x)
        assert energy(sub(y,row(x))) <= 4*energy(x)
        checks += 3
print(f'Finite rational marked/omitted-edge comparison: {checks} exact checks')
