from fractions import Fraction as F
from itertools import product
l = F(1,8)
v = l*(1-l)
def P(x):
    a,b,c = x
    return (0,b,0)
def Q(x):
    a,b,c = x
    k = b+(1-l)*c
    return (0,l*k,k)
def reflect(p,x):
    return tuple(2*a-b for a,b in zip(p(x),x))
def forward(x):
    return reflect(P,reflect(Q,x))
def backward(x):
    return reflect(Q,reflect(P,x))
def pair(x,y,sign):
    return x[0]*y[0]+sign*(x[1]*y[1]+v*x[2]*y[2])
assert forward((0,1,0)) == (0,F(-3,4),-2)
assert backward((0,1,0)) == (0,F(-3,4),2)
assert forward((0,0,1)) == (0,F(7,32),F(-3,4))
for x in product(range(-2,3), repeat=3):
    assert backward(forward(x)) == forward(backward(x)) == x
    for y in [(1,0,0),(0,1,0),(0,0,1)]:
        for sign in (-1,1):
            for f in (forward,backward):
                assert pair(f(x),f(y),sign) == pair(x,y,sign)
print("125 vectors and 1500 pairing checks passed")
