from fractions import Fraction as F
from itertools import product
checks=0
def ck(v):
    global checks
    assert v
    checks+=1
# The stock matched single-pulse preparation has a one-site inlet at d.
# Unit integer amplitudes for exhaustive indexing, signed rational fixtures for energy and errors.
def frame(d,t,n):
    return tuple(t if d==n+i else F(0) for i in range(4))
def charge(r,d,n):
    return r if n<=d+1 else F(0)
def observed(history,k):
    m=len(history)-1
    if k<=m:return history[k][0]
    return history[m][min(k-m,3)]
def decoder(r,u,history,h):
    return r*(1-u*sum((observed(history,k) for k in range(max(0,h-1))),F(0)))
r=u=t=F(1)
for m in range(70):
    for d in range(75):
        hist=[frame(d,t,n) for n in range(m+1)]
        for k in range(m+4): ck(observed(hist,k)==(t if k==d else 0))
        acc=F(0)
        # One finite sum per horizon, computed incrementally.
        for h in range(m+6):
            if h>=2:acc+=observed(hist,h-2)
            ck(r*(1-u*acc)==charge(r,d,h))
        ck(decoder(r,u,hist,m+5)==charge(r,d,m+5))
    x,y=m+4,m+5
    ck([frame(x,t,n) for n in range(m+1)]==[frame(y,t,n) for n in range(m+1)])
    ck(charge(r,x,m+5)==charge(r,y,m+5)==r)
    ck(charge(r,x,m+6)==0 and charge(r,y,m+6)==r)
for r,t,d in product([F(k,3) for k in range(-9,10)],[F(k,5) for k in range(-8,9) if k],range(12)):
    u=1/t
    for k in range(17):
        i=t if k==d else F(0)
        ck(charge(r,d,k+2)==charge(r,d,k+1)-r*u*i)
        ck(4*(r/2-charge(r,d,k))**2==r*r)
    ck(4*(r/2-charge(r,d,17))**2==r*r)
    for z in [F(-3,4),F(-1,5),F(0),F(1,2),F(2),r/2]:
        e=max(z*z,(z-r)**2)
        ck(r*r+(2*z-r)**2==2*(z*z+(z-r)**2))
        ck(r*r<=4*e)
print('exact scalar/index checks:',checks)
print('70 horizons, 75 starting positions; signed rational matched pulses and sharp squared error.')
