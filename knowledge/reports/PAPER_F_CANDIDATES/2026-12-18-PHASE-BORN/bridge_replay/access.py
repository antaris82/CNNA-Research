"""Exact rational controls for residual motion, switching, timing and memory."""
from fractions import Fraction as Q
from itertools import product, permutations
from decimal import Decimal as D, localcontext

if not __debug__:
    raise RuntimeError("Run without -O")

def rate(p):
    g = Q(p-1,p**3)
    return 1-8*g*(1-g)

def vect(p,j):
    return tuple(Q(1) if i == j else -Q(1,p-1) for i in range(p))

def energy(x):
    return Q(len(x)-1,len(x))*sum(t*t for t in x)

def residual(x,j):
    return tuple(t-x[j]*v for t,v in zip(x,vect(len(x),j)))

def step(x,j,t):
    p=len(x)
    a=rate(p)**t
    y=tuple(r+x[j]*a*v for r,v in zip(residual(x,j),vect(p,j)))
    e=(1-a*a)*x[j]**2
    assert sum(y)==0 and energy(y)+e==energy(x)
    return y,e

def trials():
    motion=live=sweeps=0
    for p in (2,3,4):
        for prefix in product((-1,0,1),repeat=p-1):
            x=prefix+(-sum(prefix),)
            for j in range(p):
                r=residual(x,j)
                for i in range(p):
                    if i==j:
                        continue
                    for ticks in (1,3):
                        y,e=step(x,i,ticks)
                        a=rate(p)**ticks
                        dy=tuple(l-u for l,u in zip(r,residual(y,j)))
                        assert (1+a)*energy(dy)==(1-a)*(1-Q(1,(p-1)**2))*e
                        assert (not any(dy))==(p==2 or e==0)
                        motion+=1
                if x[j]==0:
                    continue
                i=min((i for i in range(p) if i!=j),key=lambda i:x[j]*r[i])
                assert x[j]*r[i]<=0
                for t in (0,1,2,7):
                    y,_=step(x,j,t)
                    assert y[i]**2 >= (y[j]/(p-1))**2 > 0
                    live+=1
                for word in permutations(i for i in range(p) if i!=j):
                    y,_=step(x,j,1)
                    total=0
                    for n,i in enumerate(word):
                        y,e=step(y,i,1+n%2)
                        total+=e
                    assert total>0
                    sweeps+=1
    print("motion",motion,"live",live,"complete sweeps with second label",sweeps)

def two_orders():
    p=4
    x=(1,-1,0,0)
    for i,j in [(0,1),(1,0)]:
        for t in (1,2):
            y,h=step(x,i,t)
            _,l=step(y,j,1)
            assert l>0 and (h>energy(x)/2)==(t==2)
            print("order",i,j,"duration",t,"first",h,"leftover",energy(y),"next",l)
            if t==2:
                for word in product(range(p),repeat=4):
                    z=y
                    total=0
                    for n,c in enumerate(word):
                        z,e=step(z,c,n+1)
                        total+=e
                    assert total<=energy(y)<energy(x)/2
    x=(1,1,-1,-1)
    for n in (1,2,4,8):
        y,h=step(x,0,n)
        z,l=step(y,1,n)
        assert z[0]-z[1]==4*((1-rate(4)**n)/3)**2

def hidden():
    for p in range(3,10):
        for n in (1,2,7):
            a=rate(p)**n
            x=-a/(p-1)
            v=vect(p,0)
            u=tuple(t+x*(int(i==1)-int(i==2)) for i,t in enumerate(v))
            w=tuple(t-x*(int(i==1)-int(i==2)) for i,t in enumerate(v))
            assert energy(u)==energy(w)
            l,el=step(u,0,n)
            r,er=step(w,0,n)
            assert el==er>0 and (l[1],l[2],r[1],r[2])==(2*x,0,0,2*x)
    print("equal-energy first-output swaps",7*3)

def cost():
    count=0
    for x,y,z in product(range(-6,7),repeat=3):
        b=Q(x*x)
        w=Q((x+y)**2)
        eps=Q(y*y+z*z)
        assert (w-b)**2 <= 2*eps*(w+b)
        count+=1
    for d in (0,1,10,1000):
        u=(1,1,0)
        v=(-1,1,d)
        assert sum(x*y for x,y in zip(u,v))==0
        assert u[0]+v[0]==0
        assert u[0]**2*sum(x*x for x in u)==(u[1]**2+u[2]**2)*(v[0]**2+v[1]**2)
    print("register budget",count,"sharp full erasure",4)

def clocks():
    with localcontext() as ctx:
        ctx.prec=65
        for p in (3,4,8,64,256,1024,10**6,10**7,10**8):
            a=D(rate(p).numerator)/D(rate(p).denominator)
            m=int(D(p).ln()/(-2*a.ln()))+1
            assert a**(2*m)*p<1<=a**(2*(m-1))*p
            print("P",p,"first strict majority",m,"at P^2",m<=p*p)
    for p in range(2,18):
        x=rate(p)**2
        n=1
        while p*x**n>=1:
            n+=1
        assert p*x**n<1<=p*x**(n-1)
    print("exact first integer controls 2..17")

def alternating():
    checks=0
    for p in (2,3,4,5,8,12):
        for m in (1,2,4):
            a=rate(p)**m
            d=(1-a)/(p-1)
            den=(1+a)**2 + d*d
            def phi(x,y):
                return (1+a)**2*(x*x-y*y)-2*d*(1+a)*x*y
            mirror=[]
            for first in (0,1):
                u=(1,-1)+(0,)*(p-2)
                total=energy(u)
                sums=[0,0]
                for n in range(1,41):
                    idx=(n-1+first)%2
                    u,e=step(u,idx,m)
                    sums[idx]+=e
                    x,y=u[1-idx],u[idx]
                    assert den*(sums[first]-sums[1-first])+(-1)**n*phi(x,y)==2*d*(1+a)
                    assert total==energy(u)+sum(sums)
                    if p==4 and m==1 and n in (1,2,3,4) and first==0:
                        print('P=4 equal service after',n,'cumulative',*(float(e) for e in sums))
                        assert (sums[0]>total/2)==(n>=3) and sums[1]<total/2
                    if first==0:
                        mirror.append(tuple(sums))
                    else:
                        assert mirror[n-1]==(sums[1],sums[0])
                    checks+=1
                if p==4 and m==1 and first==0:
                    print("P=4 predicted limiting gap",2*d*(1+a)/den,
                          "fraction first",float((1+2*d*(1+a)/(den*total))/2))
    print("alternating exact prefix checks",checks)
    for p in (4,8,16,64,256):
        a=float(rate(p))
        d=(1-a)/(p-1)
        gap=2*d*(1+a)/((1+a)**2+d*d)
        target=1-1/p
        x,y=1.,-1.
        sums=[0.,0.]
        n=0
        while sums[0]<=target:
            sums[n%2]+=(1-a*a)*x*x
            x,y=y+d*x,a*x
            n+=1
            if n>1000000:
                raise RuntimeError("no crossing")
        assert sums[1]<target
        print("float P",p,"first strict half crossing",n,"asymptotic gap times P^3",gap*p**3)

trials()
alternating()
two_orders()
hidden()
cost()
clocks()
