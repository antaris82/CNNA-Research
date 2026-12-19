from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError("run without -O")
a,b=Q(3,5),Q(4,5)
def W(x,y): return -a*x+b*y,b*x+a*y
def K(x,y): return -x,y
def T(x,y): return W(*K(x,y))
def e(x,y): return x*x+y*y
assert e(a,b)==1
for i in range(-8,9):
    for j in range(-8,9):
        x,y=Q(i,7),Q(j,7)
        assert W(*W(x,y))==(x,y)
        assert e(*T(x,y))==e(x,y)
        assert T(x,y)==(a*x+b*y,-b*x+a*y)
        if x==0 and T(x,y)[0]==0:
            assert y==0
        z=(x,y)
        for n in range(32):
            z=T(*z)
            assert e(*z)==e(x,y)
for r in [Q(j,13) for j in range(-30,31)]:
    zm=(b*r,-a*r)
    zp=(b*r,a*r)
    assert e(*zm)==e(*zp)==r*r
    assert T(*zm)==(0,-r)
    assert T(*T(*zm))==(-b*r,-a*r)
    assert T(*zp)==(2*a*b*r,(a*a-b*b)*r)
    assert r==0 or T(*T(*zm))[0]!=0
print("PASS: 289 initial pair states x 32 return epochs, 61 matched phase preparations")
print("This checks only the exact rational rotation; no independent detector-event or geometry test.")
