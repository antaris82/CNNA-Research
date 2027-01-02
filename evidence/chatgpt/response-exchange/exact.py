from fractions import Fraction as Q
from itertools import product

def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def f(x): return (-x[1],x[0]-Q(3,2)*x[1],x[2],-x[3])
def g(x): return (x[1]-Q(3,2)*x[0],-x[0],x[2],-x[3])
def norm(x): return sum(t*t for t in x)-Q(3,2)*x[0]*x[1]
def energy(x): return norm(add(x,f(x)))
def price(x):return Q(1,2)*norm(x[:2])+4*x[2]**2
def rotate(t,u,v):
    c=(1-t*t)/(1+t*t)
    s=2*t/(1+t*t)
    return c*u-s*v,s*u+c*v

x=(Q(1,2),0,0,0)
u=v=x
records=[]
for w in (Q(7,16),Q(63,64)):
    u,v=f(u),g(v)
    m=sub(u,v)
    assert norm(m)==w and energy(m)==w/2
    new,signal=rotate(w,Q(1),Q(0))
    assert new**2+signal**2==1 and signal
    records.insert(0,signal)
assert records[1]==Q(224,305)
for x in [(0,0,1,0),(0,0,0,1),(0,0,0,0)]:
    assert f(x)==g(x)
n=0
for a,b,c,d in product(map(Q,[-2,-1,0,1,2]),repeat=4):
    x,y=(a,b,c,d),(c,-b,d,a)
    assert g(f(x))==f(g(x))==x and energy(x)==price(x)>=0
    assert norm(f(x))==norm(x) and energy(g(y))==energy(y)
    assert energy(add(x,y))+energy(sub(x,y))==energy(add(f(x),g(y)))+energy(sub(f(x),g(y)))
    t=norm(sub(f(x),g(y)))
    assert rotate(-t,*rotate(t,a,b))==(a,b)
    n+=1
for k in map(Q,[-2,-1,0,1,2,Q(1,2)]):
    c,s=rotate(k,Q(1),Q(0))
    assert (1-c*c)*(1-s*s)==c*c*s*s
    if k==2:assert c*c*s*s==Q(144,625)
print(n,"rational mixed states, two fresh debits, endpoints, vacuum and six empty-sector checks passed")
