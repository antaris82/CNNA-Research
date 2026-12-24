"""Exact rational controls for the binary DRP port, not the distinct CL-160 return."""
from fractions import Fraction as Q
from itertools import product
c=Q(-3,4);q=Q(7,64);f=c*c
def step(a,t):
    new=-2*a+c*t
    out=c*a+2*q*t
    assert a*a+q*t*t==out*out+q*new*new
    return new,out*out
def preload(xs):
    mem=Q(0);past=Q(0)
    for a in xs:
        mem,y=step(a,mem);past+=y
    assert past+q*mem*mem==sum(x*x for x in xs)
    return mem,past
t,past=preload([Q(1)])
assert q*t*t==Q(7,16) and past==Q(9,16)
a=Q(3,4)
runs=[list(step(x,t)) for x in (a,Q(0),-a)]
checks=0
for n in range(80):
    p,z,m=(r[1] for r in runs)
    g=f**n
    assert p==1
    assert z==Q(7,16)-Q(63,256)*g
    assert m==1-Q(63,64)*g
    assert p-m==Q(63,64)*g
    assert (p+m)/2-z-a*a==-Q(63,256)*g
    assert p-z-a*a==Q(63,256)*g
    if n in (0,1,2,8,79):
        print('n',n,'J+',p,'J0',z,'J-',m,'paired net', (p+m)/2-z-a*a)
    checks+=6
    for r in runs:
        r[0],y=step(Q(0),r[0]);r[1]+=y
# General phase-pair identity on arbitrary finite rational pumps and signals.
values=[Q(-1),Q(-3,4),Q(-1,4),Q(0),Q(1,4),Q(3,4),Q(1)]
for pump in product(values,repeat=3):
    t,past=preload(pump)
    for a in values:
        r=[list(step(x,t)) for x in (a,Q(0),-a)]
        d=(a*(-2))**2*q
        assert q*r[0][0]**2+q*r[2][0]**2==2*q*r[1][0]**2+2*d
        checks+=1
        for n in range(9):
            p,z,m=(x[1] for x in r)
            assert p+m-2*z-2*a*a==-2*d*f**n
            assert p+m-2*z-2*a*a<=0
            for x in r:
                x[0],w=step(Q(0),x[0]);x[1]+=w
            checks+=2
print('exact finite phase-pair checks',checks,'(not including step-energy assertions)')
