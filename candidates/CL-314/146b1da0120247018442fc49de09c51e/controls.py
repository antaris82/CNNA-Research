"""Exact rational scalar controls, plus ordinary real trigonometric comparator."""
from fractions import Fraction as Q
from math import tan,pi,sqrt
checks=0
def turn(x):return ((1-x*x)/(1+x*x),2*x/(1+x*x))
def mul(z,w):return (z[0]*w[0]-z[1]*w[1],z[1]*w[0]+z[0]*w[1])
for i in range(1001):
    u=Q(i,1000);v=(1-u)/(1+u);E=u*u+v*v
    assert mul(turn(v),turn(u))==(0,1)
    assert u*v+u+v==1
    assert (6-E)**2<=32 if E<=6 else True
    checks+=3
for k in range(8):
    N=2**k;e=Q(1,N);fs=[e/(1+Q(j,N)*Q(j+1,N)) for j in range(N)]
    z=(Q(1),Q(0));E=Q(0)
    for j,f in enumerate(fs):
        z=mul(turn(f),z);assert z==turn(Q(j+1,N));checks+=1; E+=f*f
    assert z==(0,1);assert Q(1,2*N)<=E<=Q(1,N);checks+=2
    for d in [0,1,2,5,16]:
        m1=sum((j+d)*f*f for j,f in enumerate(fs));m2=sum((j+d+1)**2*f*f for j,f in enumerate(fs))
        assert 2*(d+1)+Q(2*(d+1)**2,d+N+1)<=8*m2
        assert m1<=(d+N)*Q(1,N)
        if N>=2:assert m1>=Q(1,16)
        checks+=3 if N>=2 else 2
    opt=N*tan(pi/(4*N))**2
    assert opt<=float(E)+1e-14
    print('contacts',N,'rational stock E',float(E),'real optimum',opt)
for h in range(3):
    k=h+1;N=2**k;fs=[];z=(Q(1),Q(0))
    for i in range(N):
        e=Q(1,2**(k+i))
        for j in range(2**i):
            x=(i*2**i+j)*e;y=x+e;f=e/(1+x*y);fs.append(f);z=mul(turn(f),z);assert z==turn(y);checks+=1
    assert z==(0,1);assert sum((j+1)*f*f for j,f in enumerate(fs))<=Q(1,2**h);checks+=2
print('native two-contact positive equal-pulse budget (ordinary decimal evaluation)',2*(sqrt(2)-1)**2,'stock rational',Q(13,36))
print('exact rational assertions',checks,'plus 8 ordinary-real comparison checks')
