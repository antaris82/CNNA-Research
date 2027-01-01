from fractions import Fraction as F
from itertools import product
c,d,w = F(-3,4),F(7,32),F(7,64)

def contact(x,b):
    return c*x+d*b,c*b-2*x

def send(b,n):
    rail = [F(0)]*n + [b/8]*7
    assert sum(v*v for v in rail)==w*b*b
    for _ in range(n):
        assert rail.pop(0)==0
    return sum(rail)*8/7

def run(x,b,n,sign):
    y,v = contact(x,b)
    z,t = contact(0,send(v,n))
    result = sign*send(t,n)
    assert x*x+w*b*b==y*y+z*z+w*result*result
    return y,z,result

for n,sign,i in product(range(9),[1,-1],range(-8,9)):
    x = F(i,3)
    q = -sign*c
    fixed = 2*q*x/(1+c*q)
    y,z,b = run(x,fixed,n,sign)
    assert fixed==b
    assert y==(0 if sign==1 else -F(24,25)*x)
    b = F(0)
    for k in range(12):
        out,z,b=run(x,b,n,sign)
        assert out-y==(sign*c*c)**k*(c*x-y)
print("306 stationary and 3672 transient round trips passed")

def transfer(t,z):
    x,y=z
    return t*y-x,y-t*x

for word in product([c,-c,F(1,2),F(-1,5)],repeat=5):
    x,y,q=F(1),F(0),F(0)
    for t in word:
        u,v=transfer(t,(x,y))
        x,y=-u,v
        q=(q+t)/(1+q*t)
        assert -y/x==q and abs(q)<1
print("1024 oriented products passed")
