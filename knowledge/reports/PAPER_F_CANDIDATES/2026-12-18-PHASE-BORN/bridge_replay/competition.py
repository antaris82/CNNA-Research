"""Independent finite controls for CL-133 through CL-136. Run with Python 3."""
from fractions import Fraction as Q
from decimal import Decimal as D, localcontext
from math import asin, sin, cos, sqrt, pi
if not __debug__:
    raise RuntimeError("Run without -O")

def reserve():
    angle=Q(1,8)
    c,d=2*angle-1,2*(1-angle)*angle
    t=Q(0)
    out=[]
    for a in [c,c+2*d]+[0]*256:
        y,u=a*c+t*d,-2*a+t*c
        assert y*y+angle*(1-angle)*u*u==a*a+angle*(1-angle)*t*t
        out.append(y)
        t=u
    fresh=[(Q(0),Q(0))]+[((v+u)/2,(v-u)/2) for u,v in zip(out[::2],out[1::2])]
    assert fresh[1:3]==[(Q(9,16),0),(-Q(7,512),Q(49,512))]
    assert all(x and y for x,y in fresh[2:])
    for u,v in zip(fresh[2:],fresh[3:]):
        assert tuple(q*Q(9,16) for q in u)==v
    print("reserve",len(fresh),"rounds checked",fresh[:3])

def switched():
    for a,b in [(323,-12),(323,12),(1,0)]:
        c=Q(2,3)*a-Q(1,18)*b
        y=b+c/18
        assert c*c+y*y<=a*a+b*b
        print("ordered",a,b,"first",c,"second",y)
        assert (y==0)==(b==-12)
    d=Q(1,18)
    for a in range(-18,19):
        for b in range(-18,19):
            u,v=Q(2,3)*a-d*b,Q(b)
            forward,reverse=v+d*u,Q(2,3)*a
            assert forward**2+reverse**2==(1-d)**2*(u*u+v*v)+2*d*(u+v)**2
            assert (forward==reverse==0)==(a==b==0)
            if (a,b)==(17,-12):
                assert u==-v==12 and reverse==-forward==Q(34,3)
                assert 1-forward**2/v**2==1-reverse**2/u**2==Q(35,324)
                print("matched orders",u,v,forward,reverse)
    print("order identity for 1369 integer preparations PASS")
    p=4
    t=Q(p-1,p**3)
    a=1-8*t*(1-t)
    for n in range(1,130):
        delta=(1-a**n)/(p-1)
        vals=[]
        for w in (-1,1):
            x=[1,w,-1,-w]
            r=[a**n]+[e+delta for e in x[1:]]
            assert sum(r)==0
            assert Q(p-1,p)*sum(e*e for e in r)+(1-a**(2*n))==3
            vals.append(r[1]**2)
        assert 0<vals[0]<1<vals[1]
        if n==1: print("P=4 neighbor squared reads",*vals)
    print("P=4 matched controls over 129 horizons PASS")

def beats():
    for p in (3,4,8,16,64,256,1024,4096):
        t=Q(p-1,p**3)
        r=(1-8*t*(1-t))**2
        q=float(1-r)
        d=4*(asin(1/p)-asin(sqrt((p-2)/p**3)))
        c,s=cos(d),sin(d)
        # Diagonal input, apply the matrix and square the difference of the two coordinates.
        with localcontext() as ctx:
            ctx.prec=55
            u=D(1)/p
            v=(D(p-2)/p**3).sqrt()
            A,B=(1-u*u).sqrt(),(1-v*v).sqrt()
            C,S=A*B+u*v,u*B-v*A
            for _ in range(2):
                C,S=C*C-S*S,2*C*S
            a=(D(r.numerator)/r.denominator).sqrt()
            x=y=1/D(2).sqrt()
            X,Y=a*(C*x-S*y),a*(S*x+C*y)
            second=float((1-a*a)*(X-Y)**2/2)
        assert abs(second-q*float(r)*s*s)<1e-10*second
        full=(1-(q/complex(q+2*float(r)*s*s,-2*float(r)*s*c)).real)/2
        for n in range(64):
            x,y=cos(pi*n/32),sin(pi*n/32)
            X,Y=c*x-s*y,s*x+c*y
            for sign in (-1,1):
                assert (x+sign*y)**2+float(r)*(X+sign*Y)**2 >= float(r)*s*s-1e-14
        print("P",p,"P^6 * second R",round(p**6*second,7),"infinite R",round(full,10))
    assert abs(p**6*second-256)<0.1 and abs(full-0.1)<0.0001

reserve()
switched()
beats()
