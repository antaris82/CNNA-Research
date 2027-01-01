from fractions import Fraction as F
from itertools import product

def scatter(x,y,u):
    k=F(2,3)*(x+y+u)
    return x-k,y-k,u-k

count=0
for a,b in product(range(-3,4),repeat=2):
    for stream in product([-1,0,1],repeat=4):
        x,y=F(a),F(b)
        supply=spent=drain=0
        for u in stream+(0,)*5:
            q=x+y
            X,Y,z=scatter(x,y,u)
            assert scatter(X,Y,z)==(x,y,u)
            assert X-Y==a-b and 3*(X+Y)==-q-4*u
            assert X*X+Y*Y+z*z==x*x+y*y+u*u
            assert ((X,Y)==(x,y))==(u==-q)
            supply+=u*u
            spent+=6*q*q
            drain+=z*z
            assert spent+9*(X+Y)**2<=9*(a+b)**2+24*supply
            assert X*X+Y*Y+drain==a*a+b*b+supply
            count+=1
            x,y=X,Y
assert scatter(1,-1,0)==(1,-1,0)
assert scatter(1,1,0)==(F(-1,3),F(-1,3),F(-4,3))
assert scatter(1,0,1)==(F(-1,3),F(-4,3),F(-1,3))
assert scatter(1,0,-1)==(1,0,-1)
print(count,'exact updates passed')
