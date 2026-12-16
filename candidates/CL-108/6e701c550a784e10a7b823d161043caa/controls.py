from fractions import Fraction as Q
from itertools import product

grid = [Q(k,3) for k in range(-4,5)]
def d(z):
    return sum(t*t for t in z)
n = 0
for a,b,x,y in product(grid,repeat=4):
    u = (a*x, a*y)
    v = (b*y, -b*x)
    w = tuple(s+t for s,t in zip(u,v))
    m = tuple(s-t for s,t in zip(u,v))
    assert d(w)-d(m) == 4*sum(s*t for s,t in zip(u,v))
    v = (b*y, b*x)
    w = tuple(s+t for s,t in zip(u,v))
    m = tuple(s-t for s,t in zip(u,v))
    assert d(w)-d(m) == 4*sum(s*t for s,t in zip(u,v))
    assert (a*x+b*y)**2-(a*x-b*y)**2 == 4*a*b*x*y
    n += 1
for t,l,r in product(grid,range(1,8),range(1,8)):
    a = (1-t*t)/(1+t*t)
    b = 2*t/(1+t*t)
    p,q = a*a*l+b*b*r,b*b*l+a*a*r
    assert p+q == l+r
    assert p-q == (a*a-b*b)*(l-r)
    assert (a*a-b*b)**2 < 1 if a*b else (a*a-b*b)**2 == 1
    n += 1
sets=[[(1,0),(1,0),(0,1),(0,1)],
      [(Q(3,5),Q(4,5)),(Q(3,5),-Q(4,5)),(Q(4,5),Q(3,5)),(Q(4,5),-Q(3,5))]]
v=[tuple(sum(f(x,y) for x,y in a)/4 for f in
   [lambda x,y:Q(x*x),lambda x,y:Q(y*y),lambda x,y:Q(x*y),lambda x,y:Q(x*x*y*y)]) for a in sets]
assert v==[(Q(1,2),Q(1,2),0,0),(Q(1,2),Q(1,2),0,Q(144,625))]
print(f'{n} exact contrast and mixing controls; second/fourth moments witness PASS')
