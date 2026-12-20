"""Independent exact checks on the two-port recurrence, normalized by beta."""
from fractions import Fraction as F
from itertools import product

def check(ok):
    if not ok:
        raise ArithmeticError("failed exact comparison")

def mul(v,w):
    x,y=v
    s,t=w
    return (x*s-y*t, x*t+y*s)

def add(v,w):
    return (v[0]+w[0],v[1]+w[1])

def scale(t,v):
    return (v[0]*t,v[1]*t)

def dot(v,w):
    return v[0]*w[0]+v[1]*w[1]

def det(v,w):
    return v[0]*w[1]-v[1]*w[0]

def turn(v,w):
    n=dot(v,v)
    return dot(v,w)/n,det(v,w)/n

def mode(v,h):
    return (v[0],h*v[1])

def send(a,x,order):
    emitted=[None,None]
    for i in (order,1-order):
        emitted[i]=x
        x=a*x
    return x,tuple(emitted)

one=(F(1),F(0))
zero=(F(0),F(0))
trains=steps=phases=checks=0
for width in [2,3,4,5,7,11,17,31,101]:
    frac=F(1,width)
    gap=frac*frac*(1-frac)
    a=1-8*gap*(1-gap)
    r=a*a
    beta2=16*gap*(1-gap)*(1-2*gap)**2
    check(r+beta2==1 and 0<r<1)
    dirs=[(F(1),a),(a,F(1))]
    rotations={(i,j):turn(v,w) for i,v in enumerate(dirs) for j,w in enumerate(dirs)}
    check(rotations[0,1]==(2*a/(1+r),beta2/(1+r)))
    for bits in product([0,1],repeat=7):
        x=F(1)
        history=[]
        pulse_energy=F(0)
        rot=one
        areas=[]
        for n,d in enumerate(bits):
            old=x
            x,v=send(a,old,d)
            history.append(v)
            pulse_energy+=beta2*dot(v,v)
            check(x==r**(n+1) and x*x+pulse_energy==1)
            check((v[0]**2>v[1]**2)==(d==0))
            check(abs(beta2*(v[0]**2-v[1]**2))==beta2**2*old**2)
            observed=r*x+beta2*dot(history[0],v)
            check(old-observed==(0 if d==bits[0] else beta2*(1-a)**2*old))
            if n:
                rot=mul(rot,rotations[bits[n-1],d])
                check(rot==rotations[bits[0],d])
                area=beta2*det(history[-2],v)
                check((area==0)==(bits[n-1]==d))
                if areas:
                    check(area*areas[-1]<=0)
                areas.append(area)
            steps+=1
        trains+=1
    for t in [F(i,3) for i in range(-9,10)]+[None]:
        z=(-F(1),F(0)) if t is None else ((1-t*t)/(1+t*t),2*t/(1+t*t))
        check(dot(z,z)==1)
        for hand,first,weak in product([1,-1],[0,1],[False,True]):
            h=scale(r,z)
            h2=mul(h,h)
            divisor=add(one,scale(-1,h2))
            second=1-first if weak else first
            num=add(mode(dirs[first],hand),mul(h,mode(dirs[second],hand)))
            check(dot(num,num)>0 and dot(divisor,divisor)>0)
            x=F(1)
            weight=one
            partial=zero
            rem=one
            d=first
            for n in range(10):
                x,v=send(a,x,d)
                partial=add(partial,mul(weight,mode(v,hand)))
                weight=mul(weight,z)
                d=int((v[0]>v[1])==weak)
                if n%2==1:
                    rem=mul(rem,h2)
                    check(mul(partial,divisor)==mul(num,add(one,scale(-1,rem))))
                    check(partial!=zero)
                    checks+=1
            phases+=1
print(f"PASS {trains} seven-round trains, {steps} steps, {phases} phase/feedback/hand cases, {checks} exact even-prefix identities")
