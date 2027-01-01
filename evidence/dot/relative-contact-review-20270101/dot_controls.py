from fractions import Fraction as F
from itertools import product
c,d,w=F(-3,4),F(7,32),F(7,64)
def step(x,m): return c*x+d*m,-2*x+c*m
def pair(x,y,m):
    u,M=step(x,m);v,N=step(y,M)
    a,b=(v+u)/2,(v-u)/2
    assert u*u+w*M*M==x*x+w*m*m
    assert v*v+w*N*N==y*y+w*M*M
    assert 2*(a*a+b*b)+w*N*N==x*x+y*y+w*m*m
    assert a*a-b*b==u*v
    return a,b,N
def run(xs):
    xs=list(map(F,xs))
    if len(xs)%2: xs.append(F(0))
    m=F(0); A=B=F(0); E=F(0); records=[]
    for j in range(0,len(xs),2):
        a,b,m=pair(xs[j],xs[j+1],m)
        A+=2*a*a; B+=2*b*b; E+=xs[j]**2+xs[j+1]**2
        assert A+B+w*m*m==E
        records.append((a,b,m,A,B))
    return records
n=cycles=0
for gaps,a,z in product(range(0,21),[F(j,7) for j in range(-8,9)],[F(j,11) for j in range(-8,9)]):
    for delay in (0,1):
        xs=[0,0]+[0]*delay+[a]+[0]*(2-delay+2*gaps)+[z]+[0]*14
        r=run(xs); s=run([0,0]+xs)
        assert s[0]==(0,0,0,0,0) and s[1:]==r
        assert r[gaps+1][2]==-2*a*c**(1-delay+2*gaps)
        cycles+=len(r)
        n+=1
print("independent pulse histories",n,"pair cycles",cycles)
print("exact two examples, full-tail control (reduced recurrence):")
for xs in ([0,0,1,0,0,1],[0,0,0,1,0,1],[0,0,0,1,0,0,1,0]):
    r=run(xs)
    a,b,m,A,B=r[-1]
    aa,bb,end=pair(0,0,m)
    tailA=2*aa*aa/(1-c**4);tailB=2*bb*bb/(1-c**4)
    assert tailA+tailB==w*m*m
    assert A+B+tailA+tailB==sum(x*x for x in xs)
    print("xs",xs,"newest",(a,b),"memory",m,"cumulative",(A,B),"tail",(tailA,tailB),"total",(A+tailA,B+tailB))
    if m: assert aa*bb!=0
# ClockCheck: return two slots later. Validate delay of entire output history, including tail.
def loop(xs,delay,n):
    xs=[F(0)]*delay+list(map(F,xs))+[F(0)]*n
    first=second=F(0); ys=[]; zs=[]; stock=F(0)
    for x in xs[:n]:
        y,v=step(x,first); z=d*v; r=c*v
        assert y*y+z*z+w*r*r==x*x+w*first*first
        ys.append(y);zs.append(z);first,second=second,r
        stock+=x*x-y*y-z*z
        assert stock==w*(first*first+second*second)
    return ys,zs,(first,second)
k=0
for m,a in product(range(1,21),[F(j,5) for j in range(-10,11)]):
    xs=[v for i in range(m) for v in (a*(-1)**i,F(0))]
    n=2*m+12; x=loop(xs,0,n); y=loop(xs,1,n+1)
    assert y[0]==[0]+x[0] and y[1]==[0]+x[1] and x[2]==y[2]
    k+=1
print("ClockCheck two-slot delay and all port ledgers",k)
