from fractions import Fraction as F
from itertools import product
c,d,w=F(-3,4),F(7,32),F(7,64)
def step(a,b,s=1):
    y,v=c*a+d*b,c*b-2*a
    z,r=d*v,s*c*v
    assert a*a+w*b*b==y*y+z*z+w*r*r
    return y,z,r
n=0
for a,b in product([F(j,7) for j in range(-10,11)],[F(j,9) for j in range(-12,13)]):
    yp,zp,rp=step(a,b)
    ym,zm,rm=step(a,b,-1)
    assert (yp,zp,rp)==(ym,zm,-rm)
    assert step(-a,-b)==tuple(-q for q in (yp,zp,rp))
    assert (rp==-b)==(rm==b)
    n+=1
print("one-cycle sign/covariance and energy:",n)
for a in [F(j,5) for j in range(-10,11)]:
    b=2*c*a/(1+c*c)
    y,z,r=step(a,b)
    assert r==-b and 25*y==-24*a
    assert step(-a,-b)==(-y,-z,b)
    b1=b2=F(0); led1=led2=F(0)
    for k in range(32):
        s=(-1)**k
        y1,z1,b1=step(s*a,b1)
        y2,z2,b2=step(a,b2,-1)
        assert (y1,z1,b1)==(s*y2,s*z2,-s*b2)
        led1+=y1*y1+z1*z1
        led2+=y2*y2+z2*z2
        assert led1+w*b1*b1==led2+w*b2*b2==(k+1)*a*a
print("alternating stationary loads: 21; empty-start cycle comparisons: 672")
n=0
for coeffs in product([F(-3,4),F(-1,5),F(0),F(2,7),F(9,10)],repeat=5):
    q=F(0);D,N=F(1),F(0)
    for a in coeffs:
        q=(a+q)/(1+a*q)
        D,N=D+a*N,N+a*D
        assert D>abs(N) and q==N/D
        n+=1
print("quarter-wave reduced factor steps:",n)
q=F(0)
for k in range(1,30):
    q=(c+q)/(1+c*q)
    assert q==F(1-7**k,1+7**k)
    if k<=4: print(k,q)
print("29 identical-factor controls PASS; no spatial realization claimed")
