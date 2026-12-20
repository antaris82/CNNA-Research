from fractions import Fraction as Q
from itertools import product

weights = (Q(1), Q(3,2))
vectors = tuple(product((Q(-1),Q(-1,3),Q(0),Q(1,2),Q(1)), repeat=2))
def delta(x,y):
    return sum((w*(a-b)**2 for w,a,b in zip(weights,x,y)), Q(0))

def flip(u,x):
    return tuple(-a if i==u else a for i,a in enumerate(x))

checks = 0
for u,v in product(range(2),repeat=2):
    for y,x,x1 in product(vectors,repeat=3):
        Ax,Ay,Ry = flip(u,x),flip(u,y),flip(v,y)
        d0,dt,d1,df = delta(y,x1),delta(x1,Ax),delta(x,y),delta(Ay,Ry)
        assert delta(Ax,Ay) == d1
        assert delta(y,Ry) <= 4*(d0+dt+d1+df)
        for k in range(3):
            eps = Q(1,2**k)
            if delta(y,Ry) > eps:
                assert max(d0,dt,d1,df) > eps/16
            checks += 1

for size in range(2, 11):
    scan = tuple(range(size))*17
    schedules = [tuple(j for b in scan for j in (r,b)) for r in range(2)]
    for n in range(1,len(scan)+1):
        a,b = (sched[:2*n] for sched in schedules)
        assert a.count(0)-b.count(0)==n
        assert b.count(1)-a.count(1)==n
        assert a[1::2] == b[1::2]
        checks += 3

prev = Q(2)
for n in range(65):
    x = Q((-1)**n,n+1)
    xn = Q((-1)**(n+1), n+2)
    defect = (xn+x)**2
    assert 0 < defect < prev
    assert n != 0 or x == 1
    prev = defect
print(f'{checks} exact rational budget and covering-count checks; 65 nonzero-start vanishing-defect stages')
