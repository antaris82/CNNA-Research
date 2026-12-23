from fractions import Fraction as F
from itertools import product
from collections import Counter

count=Counter()

def test(label, ok):
    if not ok:
        raise ArithmeticError(label)
    count[label]+=1

zero=F(0)
one=F(1)
for a,q in ((F(3,5),F(4,5)),(F(7,25),F(24,25)),(F(12,13),F(5,13))):
    Q=q**2
    for r,u in product((zero,one,F(-4)),(zero,one,F(-2),F(1,9))):
        for dr,du,h0,y0 in ((zero,zero,zero,zero),(F(-1,5),F(1,3),F(2,7),F(-2,3)),(F(-1),F(-1),F(1),zero)):
            for train in ((zero,)*4,(one,zero,zero,zero),(F(-1,2),one,one,F(1,4)),tuple(F((-1)**i,i+2) for i in range(25))):
                R,H,Y,U = r+dr,h0,y0,u+du
                inp=sum(t*t for t in train)
                delta=dr**2+du**2+h0**2+y0**2+inp
                m=R**2+U**2+H**2+Y**2+inp
                C=6*Q+(16*Q+64)*m*m
                c=6*Q+(16*Q+64)*U*U*m
                test('monotonicity',0<c<=C)
                D=J=F(0)
                V=4*Q*(H**2+Y**2)+Q**2*H**2
                initial=V
                for t in train:
                    z=U*t
                    r1=((1-z*z)*R-2*z*H)/(1+z*z)
                    h1=(2*z*R+(1-z*z)*H)/(1+z*z)
                    d,y1=a*h1-q*Y,q*h1+a*Y
                    h2,f=a*d-q*t,q*d+a*t
                    test('midpoint',h1-H==z*(R+r1))
                    test('bank equation',q*h2==a*f-t)
                    X=h2**2+y1**2
                    V1=4*Q*X+Q**2*h2**2
                    test('step', V1+2*Q*f*f<=V+c*t*t)
                    J+=f*f
                    D+=t*t
                    test('potential', V1+2*Q*J<=initial+c*D)
                    test('charge', (r+dr)**2-r1*r1<=X+J)
                    test('relative',2*Q*(X+J)<=C*delta)
                    R,H,Y,V=r1,h2,y1,V1
print('additional rational checks',sum(count.values()),dict(count))
