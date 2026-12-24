from fractions import Fraction as Q
from itertools import product
def step(x,y):return ((-3*x-7*y)/4,(x-3*y)/4)
def window(x,y,i):
    out=[]
    for _ in range(3):
        out.append((7*y*y if i else x*x)/2)
        x,y=step(x,y)
    return out
def lin(w):a,c,d=w;return (8*a-2*c+8*d)/7
def shape(w):a,c,d=w;return (2*c-a-d,d-a)
checks=0
for x,y in product(range(-12,13), repeat=2):
    x,y=Q(x),Q(y)
    t=(x*x+7*y*y)/2
    for i in (False,True):
        w=window(x,y,i)
        assert lin(w)==t
        for b in (Q(0),Q(-7,3),Q(15,8)):
            r=[v+b for v in w]
            a,c=shape(r)
            assert shape(w)==(a,c)
            assert 441*t*t==64*(9*a*a+7*c*c)
            assert lin(r)==t+2*b
            assert (lin(r)-t)/2==b
            checks+=1
# Independent residual errors at vertices of the cube.
bounds=[]
for e in product((-1,1),repeat=3):
    a,c=shape(e)
    bounds.append(Q(16*a*a,49)+Q(16*c*c,63))
assert max(bounds)==Q(256,49)
# Unknown gain countercheck: a scaled port and inverse-square gain have
# the same raw rows; the normalized capacity is not the same.
assert [v*Q(1,4) for v in window(Q(2),Q(4),False)]==window(Q(1),Q(2),False)
assert (Q(2)**2+7*Q(4)**2)/2 != (Q(1)**2+7*Q(2)**2)/2
print('exact affine-baseline fixtures',checks)
print('error cube vertices',len(bounds),'maximum squared quadrature error',max(bounds))
print('unknown-gain ambiguity fixture PASS')
