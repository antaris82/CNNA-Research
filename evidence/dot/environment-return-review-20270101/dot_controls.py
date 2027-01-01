from fractions import Fraction as F
from itertools import product
c,d,w=F(-3,4),F(7,32),F(7,64)
def stage(a,b,e,x=0):
    y,z=c*x+d*a,d*b
    A,B,E=c*b,e,c*a-2*x
    assert y*y+z*z+w*(A*A+B*B+E*E)==x*x+w*(a*a+b*b+e*e)
    return A,B,E,y,z
def tail(a,b,e):
    return w*(a*a+c*c*(b*b+e*e))/(1+c*c),w*(b*b+e*e+c*c*a*a)/(1+c*c)
k=0
for a,b,e in product([F(j,7) for j in range(-4,5)],repeat=3):
    expected=tail(a,b,e); assert sum(expected)==w*(a*a+b*b+e*e)
    t=a,b,e;Y=Z=F(0)
    for n in range(12):
        A,B,E,y,z=stage(*t);t=A,B,E;Y+=y*y;Z+=z*z
        ta,tb=tail(*t)
        assert (Y+ta,Z+tb)==expected
        if n==2: assert t==(c*c*a,c*c*b,c*c*e)
        k+=1
print("arbitrary represented memory three-cycle / tail checks",k)
k=0
for x,t,q in product([F(j,5) for j in range(-7,8)],[F(j,11) for j in range(-6,7)],[F(0),F(3,5),F(9,7)]):
    # q is an inactive unit-norm orthogonal exterior coefficient, retained
    a=b=F(0);e=t;ys=[];zs=[];A=B=F(0)
    X,Y=x*x,w*t*t
    for n in range(24):
        a,b,e,y,z=stage(a,b,e,x if n==0 else F(0))
        ys.append(y);zs.append(z);A+=y*y;B+=z*z
        assert A+B+w*(a*a+b*b+e*e)+q*q==X+Y+q*q
        assert ys[0]==c*x
        if n>=1: assert ys[1]==0 and zs[1]==d*t
        if n>=2: assert ys[2]==d*c*t and zs[2]==-2*d*x
        ta,tb=tail(a,b,e)
        aa,bb=A+ta,B+tb
        assert (aa,bb)==((18*X+9*Y)/25,(7*X+16*Y)/25)
        assert aa-bb==(11*X-7*Y)/25
        k+=1
print("signed inputs/exterior/inactive coefficient and aged-record controls",k)
for X,Y in [(F(1),F(0)),(F(1),F(1)),(F(7),F(11)),(F(1),F(2)),(F(0),F(1)),(F(0),F(0))]:
    a,b=(18*X+9*Y)/25,(7*X+16*Y)/25
    assert a+b==X+Y
    if 11*X==7*Y: assert a==b
    print("active energies",X,Y,"A,B",a,b)
