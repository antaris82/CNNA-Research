from fractions import Fraction as F
from itertools import product

zero=(F(0),F(0))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def scale(r,x):return tuple(r*a for a in x)
def norm(x):return sum(t*t for t in x)
def mul(u,v):return (u[0]*v[0]-u[1]*v[1],u[1]*v[0]+u[0]*v[1])
def inv(u):return (u[0],-u[1])
def plus(x):return (x[0]+x[1])**2/2
def minus(x):return (x[0]-x[1])**2/2
def mix(u,x,w):return add(scale(u[0],x),scale(-u[1],w)),add(scale(u[1],x),scale(u[0],w))
def step(u,x,w):
    v,y=mix(u,x,w)
    return mul(u,v),y
def undo(u,v,y):return mix(inv(u),mul(inv(u),v),y)
def phase(t):return (1-t*t)/(1+t*t),2*t/(1+t*t)
checks=0
def ck(v):
    global checks
    assert v
    checks+=1
def prepared(u,d):
    a,q=u
    pulses=[(a*q,-a*q if d else a*q),((-1 if d else 1)*(q*q-a*a),q*q-a*a),(F(-1 if d else 1),F(1))]
    x=zero;ins=[]
    for y in reversed(pulses):
        x,w=undo(u,x,y)
        ins.insert(0,w)
    return x,ins,pulses
for t in [F(i,j) for j in range(2,21) for i in range(1,j)]:
    u=phase(t);a,q=u
    assert a>0 and q>0
    left,right=(prepared(u,d) for d in (False,True))
    ck(left[0]==right[0]==(2*a*q*q,F(0)))
    hist=[]
    for d,(x,ins,want) in enumerate((left,right)):
        trace=[];L=R=F(0);frozen=None
        for n in range(12):
            w=ins[n] if n<3 else zero
            v,y=step(u,x,w)
            trace.append((norm(x),norm(w),norm(y)))
            ck(norm(x)+norm(w)==norm(v)+norm(y))
            if n<3:ck(y==want[n])
            x=v;L+=plus(y);R+=minus(y)
            if n>=2:
                ck(x==zero)
                ck((L==0 and R>=2) if d else (R==0 and L>=2))
                if frozen is None:frozen=(L,R)
                ck((L,R)==frozen)
        hist.append(trace)
    ck(hist[0]==hist[1])
    floor=(a*q**3)**2
    ck(floor>0)
    for r in range(-12,13):
        x=phase(F(r,7));L=R=F(0)
        ck(norm(x)==1)
        for n in range(8):
            w=zero if n<2 else (F(n,7),F(-n,11))
            x,y=step(u,x,w)
            L+=plus(y);R+=minus(y)
            if n>=1:
                ck(L*R>=floor);ck(L>=floor);ck(R>=floor)
print(f'{checks} exact rational predicates passed; generic positive rational unit rotors and unit directions; not a claim all native rotors rational.')
