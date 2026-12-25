from fractions import Fraction as F
from random import Random
rng=Random(332)
n=0
def check(p):
    global n
    assert p
    n+=1
def sq(x): return x*x
def rot(t):
    return (1-t*t)/(1+t*t),2*t/(1+t*t)
def contact(x):
    r,k,d,u,i,y,w,z=x
    a,b=rot(u*i)
    return a*r-b*k,b*r+a*k,d,u,i,y,w,z
def undo(x):
    r,k,d,u,i,y,w,z=x
    a,b=rot(-u*i)
    return a*r-b*k,b*r+a*k,d,u,i,y,w,z
def full(x,a,b):
    r,k,d,u,i,y,w,z=contact(x)
    h=a*k-b*y
    y0=b*k+a*y
    return d,a*h-b*i,r,u,w,y0,b*h+a*i,z
def rev(x,a,b):
    d,k,r,u,w,y0,out,z=x
    h=a*k+b*out
    i=-b*k+a*out
    k0=a*h+b*y0
    y=-b*h+a*y0
    return undo((r,k0,d,u,i,y,w,z))
def energy(x):return sum(map(sq,x))
def reserve(x):return sq(x[0])+sq(x[2])
def rest(x):return energy(x)-reserve(x)
def qform(x,M):return sum(x[j]*M[j][k]*x[k] for j in range(len(x)) for k in range(len(x)))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def neg(x):return tuple(-a for a in x)
def pilot_energy(x,w):return energy(x)+w*sq(x[3])
def rand():return F(rng.randint(-8,8),rng.randint(1,8))
for _ in range(1400):
    x=tuple(rand() for _ in range(8))
    # Rational mixing fixtures; these are coordinate checks, not all native width coefficients.
    a,b=rot(rand())
    y=contact(x); z=full(x,a,b)
    check(energy(x)==energy(y)==energy(z))
    check(undo(y)==x)
    check(rev(z,a,b)==x)
    debit=sq(x[0])-sq(y[0]); gain=sq(y[1])-sq(x[1])
    check(debit==gain)
    check(sq(y[0])-sq(undo(y)[0])==-debit)
    check(reserve(x)-reserve(z)==rest(z)-rest(x))
    w=abs(rand())
    check(pilot_energy(x,w)==pilot_energy(z,w))
    check(pilot_energy(x,w)>=0)
    v=(rand(),rand(),F(0),F(0),F(0),F(0),F(0),F(0))
    M=[[rand() for j in range(8)] for k in range(8)]
    check(qform(add(x,v),M)+qform(add(x,neg(v)),M)==2*qform(x,M)+2*qform(v,M))
    # For q=0 and q=1 centered second differences retain the identical exterior.
    for q in (F(0),F(1)):
        z=tuple(list(x[:3])+[F(1),q]+list(x[5:]))
        w0=full(z,a,b)
        zp=full(add(z,v),a,b)
        zm=full(add(z,neg(v)),a,b)
        delta=add(zp,neg(w0))
        check(zm==add(w0,neg(delta)))
        check(qform(zp,M)+qform(zm,M)-2*qform(w0,M)==2*qform(delta,M))
for scale in (F(1,7),F(1),F(3,2),F(7)):
    for window in range(4,70):
        level=lambda j:scale+2*scale*j*(1-F(j,window))
        check(level(0)==scale)
        check(level(3)>level(0))
        check(level(3)-scale>level(0)-scale)
        check(scale+2*scale*3>scale)
for t in range(1,20):
    a,b=rot(F(t,19))
    x=(F(1),F(0),F(0),F(0),F(0),F(0),F(0),F(0))
    y=full(x,a,b)
    check(y==(F(0),F(0),F(1),F(0),F(0),F(0),F(0),F(0)))
    check(reserve(x)-reserve(y)==0)
    check(sq(x[0])-sq(y[0])==1)
    check(full(y,a,b)==x)
print(n,'exact rational controls; PASS')
