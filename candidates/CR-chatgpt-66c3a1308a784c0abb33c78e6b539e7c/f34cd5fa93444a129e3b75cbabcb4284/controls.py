"""Small independent rational checks of the local model and clock example."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

def dot(v,w):
    return 3*v[0]*w[0]+v[1]*w[1]+v[2]*w[2]

def factor(v,i):
    a=(1,1,0) if i==0 else (-1,-1,0)
    b=(0,1,1) if i==0 else (0,-1,1)
    x,y=dot(a,v),dot(b,v)
    return tuple(s+Q(-x+2*y,4)*l-Q(2*y+x,4)*r for s,l,r in zip(v,a,b))

def turn(v):
    return factor(factor(v,0),1)

def cones(v):
    x,y,z=v
    return (Q(x*x+(z+y)**2,32),Q(x*x+(z-y)**2,32))

def feed(a,b):
    return (Q(0),a-b,a+b)

def received(a,b):
    return cones(turn(feed(a,b)))[1]

for i,j in product(range(-10,11),repeat=2):
    a,b=Q(i,3),Q(j,5)
    v=feed(a,b)
    e=Q(dot(v,v),16)
    assert e==Q(a*a+b*b,8)
    w=turn(v)
    assert dot(w,w)==dot(v,v)
    assert w[2]/2==Q(13*a+7*b,32)
    assert received(a,b)==Q(389*a*a+382*a*b+205*b*b,4096)
    assert received(a,b)>=Q(5,32)*e
print("441 signed two-port inputs passed")

for v in product(range(-3,4),repeat=3):
    start=Q(dot(v,v),16)
    for n in range(24):
        w=turn(v)
        assert Q(dot(w,w),16)==start
        assert all(x/16+y>=start/128 for x,y in zip(cones(v),cones(w)))
        v=w
print("343 initial triples, both consecutive cone tests at 24 steps each passed")

moment=turn(feed(1,-1))[2]/2
for n in range(100):
    assert received(2*moment,0)==Q(3501,262144)*Q(169,1024)**n
    assert (received(moment,1)-received(moment,-1))/Q(3,8)==Q(191,2048)*Q(13,32)**n
    assert Q(325,8192)*(Q(15,16)*Q(1,2)**n)**2/4==Q(73125,8388608)*Q(1,4)**n
    moment=turn(feed(moment,0))[2]/2
print("100 depth coefficients passed")

def interval(a,b):
    t,x,y,z=[s-r for r,s in zip(a,b)]
    return t*t-x*x-y*y-z*z

def lab(a):
    t,x,y,z=a
    return (Q(5*t-3*y,4),Q(5*y-3*t,4),x,z)

a,b=[(Q(3,2),s*Q(3,2),0,0) for s in (-1,1)]
c,d=(3,0,0,0),(4,0,2,0)
for u,v in product((a,b,c,d),repeat=2):
    assert interval(u,v)==interval(lab(u),lab(v))
    if u in (a,b) and v in (c,d):
        assert interval(u,v)==0 and u[0]<v[0] and lab(u)[0]<lab(v)[0]
assert c[0]<d[0] and lab(d)[0]==Q(7,2)<Q(15,4)==lab(c)[0]
assert interval(c,d)==-3
print("Two laboratory clocks, 16 signed intervals and reversed ranking passed")
