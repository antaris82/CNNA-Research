from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

# The second contact coordinate is in units of sqrt(7).
def exchange(x, y):
    return (-3*x-7*y)/4, (x-3*y)/4

def tap(r, u, t):
    c, s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    return c*r-s*u, s*r+c*u

grid = [F(i, 2) for i in range(-3,4)]
for x,y,r,u in product(grid, repeat=4):
    l, m = exchange(x,y)
    t = 7*m*m
    h, v = tap(r,u,t)
    assert l*l+t == x*x+7*y*y
    assert h*h+v*v == r*r+u*u
    assert tap(h,v,-t) == (r,u)
    a, b = exchange(l,-m)
    assert (a,-b) == (x,y)
    if not u:
        assert bool(v) == bool(r and m)
assert tap(F(1),F(2),F(1)) == (-2,1)
a,b = exchange(F(1),F(0))
assert exchange(a,-b) == (1,0)
assert [7*y*y for _,y in [(a,b),exchange(a,-b),exchange(*exchange(a,-b))]] == [F(7,16),0,F(7,16)]
for retained in grid:
    assert 7*exchange(a,retained*b)[1]**2 == F(63,256)*(1+retained)**2
l, z, w, total = F(1), F(1), F(0), F(0)
closed = []
for n in range(64):
    l, m = exchange(l,F(0))
    total += 7*m*m
    assert 7*m*m == F(7,16)*F(9,16)**n
    assert l*l+total == 1
    z,w = exchange(z,w)
    assert w and z*z+7*w*w == 1
    closed.append(7*w*w)
    for count in range(65):
        assert bool(tap(F(n<count),F(0),7*m*m)[1]) == (n<count)
assert closed[:4] == [F(7,16),F(63,64),F(175,256),F(63,1024)]
for p in range(2,12):
    for d in range(p+1,20):
        l = F(0)
        for k in range(1,17):
            l = l/(p*p)+F((p-1)*(d-p),p*p*(d-1))
            assert 0 < l < F(1,p+1)
            assert (1-2*l)**2 > F(1,9)
print("2401 signed cases, 7 feedback gains, 64 steps, 65 supply lengths, 2000 angle cases passed")
