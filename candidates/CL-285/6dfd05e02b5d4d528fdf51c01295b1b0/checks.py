from fractions import Fraction as Q
from itertools import product

checks=0
def check(ok):
    global checks
    assert ok
    checks+=1
def D(z): return sum(t*t for t in z)
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def scale(a,x): return tuple(a*t for t in x)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def inv(x): return (x[0]/D(x),-x[1]/D(x))
def from_axes(x,y): return ((x+y)/2,(x-y)/2)
def axes(z): return (z[0]+z[1],z[0]-z[1])
def cost(a,t,z):
    x,y=axes(z)
    return (a*(a*x-t*y))**2+y*y
def step(a,t,z,w):
    return mul((a,t),add(scale(a,z),scale(-t,w))),add(scale(t,z),scale(a,w))
def opt(a,t,z):
    x,y=axes(z)
    return from_axes(t*(a*x-t*y),-t*y/a)
def fin(a,t,z):
    x,y=axes(z)
    return from_axes((a*x-y/t)/t,-t*y/a),from_axes(y/(t*t),0)
def cap(a,t):
    aa=a/t; k=1/(t*t); d=t/a
    return 2*aa**2+3*k**2+d**2
def gram(v,z):
    p,q=v
    return ((1+q)*z[0]/2+p*z[1]/2,p*z[0]/2+(1-q)*z[1]/2)
def inverse_gram(r,v,z):
    p,q=v
    return scale((1+3*r)/(2*r),((1-q)*z[0]-p*z[1],-p*z[0]+(1+q)*z[1]))
def powc(z,n):
    x=(Q(1),Q(0))
    for _ in range(n): x=mul(x,z)
    return x
def check_fixture(a,t,z):
    r=a*a
    moment=scale(1-r,inv(add((1,0),scale(-r,mul((a,t),(a,t))))))
    iz=inverse_gram(r,moment,z)
    I=dot(z,iz)-D(z)
    check(gram(moment,iz)==z)
    check(inverse_gram(r,moment,gram(moment,z))==z)
    check(I==cost(a,t,z)/(2*r))
    check(I>=0)
    x=z; e=Q(0)
    for n in range(9):
        check(e+r**n*I==I)
        w0,w1=fin(a,t,x)
        v,y0=step(a,t,x,w0)
        end,y1=step(a,t,v,w1)
        check(axes(y0)[1]==0)
        check(axes(v)[1]==0)
        check(axes(y1)[1]==0)
        check(end==(0,0))
        check(D(w0)+D(w1)<=cap(a,t)*D(x))
        check(e+D(w0)+D(w1)>=I)
        check(e+D(w0)+D(w1)-I<=cap(a,t)*D(x))
        w=opt(a,t,x)
        x1,out=step(a,t,x,w)
        check(axes(out)[1]==0)
        check(D(x1)+D(out)==D(x)+D(w))
        check(cost(a,t,x1)==r*cost(a,t,x))
        check(2*r*D(w)+cost(a,t,x1)==cost(a,t,x))
        # Nonoptimal dark input: arbitrary perturbation of bright coordinate.
        d=Q(n-4,9)
        v=add(w,from_axes(d,0))
        y,out=step(a,t,x,v)
        check(axes(out)[1]==0)
        check(2*r*D(v)+cost(a,t,y)==cost(a,t,x)+d*d)
        e+=D(w); x=x1
    # Finite gain, attained backward for any target direction from zero.
    for m in range(1,7):
        arot=(a,t)
        G=1-r**m
        tgt=z
        # Coefficient in x_m for inlet k is -t a^(m-1-k) U^(m-k).
        # Adjoint drives the exact target G*z.
        w=[scale(-t*a**(m-1-k),mul(powc(inv(arot),m-k),tgt)) for k in range(m)]
        v=(Q(0),Q(0))
        for wj in w: v,_=step(a,t,v,wj)
        check(v==scale(G,tgt))
        check(sum(D(wj) for wj in w)==G*D(tgt))
        check(D(v)==G*sum(D(wj) for wj in w))
        u=(Q(0),Q(0)); B=Q(0)
        for k in range(m):
            h=(Q(k-2,5),Q(k+1,7));B+=D(h);u,_=step(a,t,u,h)
        check(D(u)<=G*B)

for m,n in [(1,2),(1,3),(2,3),(1,4),(3,4),(2,5),(4,5),(1,8),(3,8),(7,8)]:
    u=Q(m,n)
    a=(1-u*u)/(1+u*u);t=2*u/(1+u*u)
    for t in (t,-t):
        check(a*a+t*t==1 and a>0 and t!=0)
        for x,y in product(range(-3,4),repeat=2):
            check_fixture(a,t,(Q(x,3),Q(y,4)))
print("EXACT_RATIONAL_PASS",checks)
