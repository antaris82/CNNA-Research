from fractions import Fraction as Q
from itertools import product

def test(left, right, init):
    n, m = len(left), len(right)
    u, v = sum(left)/n, sum(right)/m
    cur = (u-v)/(1+Q(1,n)+Q(1,m))
    X, Y = u-cur/n, v+cur/m
    fe = lambda x,y: sum((x-a)**2 for a in left)+sum((y-b)**2 for b in right)+(x-y)**2
    fl = lambda y: (n*u+y)/(n+1)
    fr = lambda x: (m*v+x)/(m+1)
    nx = fl(fr(init))
    g = Q(1,(n+1)*(m+1))
    e0, e1 = fe(init,fr(init))-fe(X,Y), fe(nx,fr(nx))-fe(X,Y)
    assert fl(Y) == X and fr(X) == Y
    assert nx-X == g*(init-X) and fr(nx)-Y == g*(fr(init)-Y)
    assert e1 == g*g*e0 and e0 >= 0
    assert e1 <= e0/16
    assert (g == Q(1,4)) == (n == 1 and m == 1)
    return e0,e1

checks = 0
for n,m,shift,init in product(range(1,17),range(1,17),range(-2,3),range(-3,4)):
    left = [Q(2*i+shift,3) for i in range(n)]
    right = [Q(i-2*shift,5) for i in range(m)]
    test(left,right,Q(init,2))
    checks += 1
pair = test([Q(0)], [Q(0)], Q(1))
assert pair == (Q(3,2), Q(3,32))
print("exact joined-star cases:", checks)
print("sharp singleton fixture: excess", pair[0], "to", pair[1], "ratio", pair[1]/pair[0])
print("CONTROL_PASS (finite fixture only; universal proof is the Lean replay)")
