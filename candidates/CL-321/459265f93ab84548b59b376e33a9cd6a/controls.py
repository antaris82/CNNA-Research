from fractions import Fraction as F
from itertools import product
checks=0
def ck(x):
    global checks
    assert x
    checks+=1
def res(z,x):
    return x[2]-x[1]-z*(x[3]-x[0])
a=F(1,4)
for z,zp,W,q,v,d,b in product((F(1,7),F(1,3),F(2,3),F(6,7)),(F(1,9),F(1,2),F(8,9),F(1,3)),(F(1,3),F(1),F(5)),(F(-2),F(0),F(3,2)),(F(-3),F(1,2),F(2)),(F(-4),F(0),F(3)),(F(-2),F(0),F(3))):
    I=z*W
    t=(F(0),(W-I)/2,(W+I)/2,W)
    # Exact four-contrast identities, not an apparatus simulation.
    c=(F(1,7),F(-2,5),F(-2,5)-v*q,F(1,7)-a*v*q)
    x=tuple(ci+b+d*ti for ci,ti in zip(c,t))
    response=lambda r,q:(1-a*r)*v*(-q)
    ck(0<I<W)
    ck(1-a*z>F(3,4))
    ck(res(z,x)==response(z,q))
    ck(res(zp,x)-res(z,x)==(z-zp)*(x[3]-x[0]))
    ck(res(zp,x)-response(zp,q)==(z-zp)*d*W)
    fitted=-res(zp,x)/((1-a*zp)*v)
    ck((1-a*zp)*v*(q-fitted)==(z-zp)*d*W)
    if d==0:ck(fitted==q)
    if d!=0 and z!=zp:ck(fitted!=q)
    # arbitrary affine time-coordinate changes and nuisance parameters
    tt=tuple(F(-5)+F(7,3)*ti for ti in t)
    xx=tuple(ci+F(2)+F(-3,5)*ti for ci,ti in zip(c,tt))
    ck(tt[3]-tt[0]>0 and tt[2]-tt[1]==z*(tt[3]-tt[0]))
    ck(res(z,xx)==res(z,x))
print('exact rational controls:',checks)
print('Signed phase-difference identities, affine time invariance, ratio-induced nuisance drift and fitted bias.')
