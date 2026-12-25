from fractions import Fraction as F
from collections import Counter
from itertools import product

def ge0(x):
    a,b=x
    if a>=0 and b>=0:return True
    if a<0 and b<0:return False
    return a*a>=7*b*b if a>=0 else 7*b*b>=a*a

def add(x,y): return x[0]+y[0],x[1]+y[1]
def pay(r,w):
    h=add(r,w)
    if ge0(add(h,(F(-1),F(0)))):return 1,add(h,(F(-1),F(0)))
    return 0,h

def ideal(N):
    a,b=F(1),F(0);rA=rB=(F(0),F(0));rows=[]
    for _ in range(N):
        p,rA=pay(rA,(F(1,2),a*b));q,rB=pay(rB,(F(1,2),-a*b))
        rows.append((p,q))
        a,b=-F(3,4)*a-F(7,4)*b,F(1,4)*a-F(3,4)*b
    return rows

rows=ideal(2048)
assert rows[0]==(0,0) and all(a+b==1 for a,b in rows[1:])
assert rows[1:5]==[(0,1),(0,1),(1,0),(1,0)]
table=Counter(zip(rows,rows[1:]))
assert sum(table.values())==len(rows)-1
assert abs(table[((0,1),(1,0))]-table[((1,0),(0,1))])<=1
masked=[row if i%11 else (0,0) for i,row in enumerate(rows)]
assert len(masked)==len(rows) and all(masked[i]==(0,0) for i in range(0,len(rows),11))
assert Counter(zip(masked,masked[1:]))[((0,0),(0,0))] == 0
print('exact native Q(sqrt7) original rank fixtures',len(rows))
print('adjacent counts incl startup',sorted(table.items()))
print('missing-herald original nonrenumbered row count',len(masked),'none',masked.count((0,0)))

# Scalar equal-split/credit check, not a physical firing model.
def balance(x,y,N):
    a,b=(x,F(0)),(y,F(0)); r=[]
    for _ in range(N):
        i,a=pay(a,(F(1,2),F(0)));j,b=pay(b,(F(1,2),F(0)));r.append((i,j))
    return r
assert balance(F(0),F(0),4)==[(0,0),(1,1),(0,0),(1,1)]
assert balance(F(0),F(1,2),4)==[(0,1),(1,0),(0,1),(1,0)]

corr=[(1,1),(0,0)]; anti=[(1,0),(0,1)]
assert tuple(map(sum,zip(*corr)))==tuple(map(sum,zip(*anti)))==(1,1)
assert sum(a*b for a,b in corr)==1 and sum(a*b for a,b in anti)==0
print('fixed split and correlated background controls PASS')

def step(st,i,a,b):
    r,d,h,y,u,spectator=st
    k=u*i;c=(1-k*k)/(1+k*k);s=2*k/(1+k*k)
    rc=c*r-s*h;hc=s*r+c*h
    ret=b*hc+a*y;drive=a*hc-b*y
    f=b*drive+a*i;bank=a*drive-b*i
    nx=(d,rc,bank,ret,u,spectator)
    assert sum(x*x for x in st)+i*i==sum(x*x for x in nx)+f*f
    return nx,f,r*r-rc*rc
fixtures=0
for j in range(2,16):
    for k in range(1,j):
        v=F(k,j);a=(1-v*v)/(1+v*v);b=2*v/(1+v*v)
        on=(b,b,F(0),F(0),F(1),F(0));off=(F(0),b,F(0),F(0),F(1),b)
        assert sum(x*x for x in on)==sum(x*x for x in off)
        on,f0,d0=step(on,F(0),a,b);off,g0,e0=step(off,F(0),a,b)
        assert f0==g0==d0==e0==0
        on,f1,d1=step(on,F(1),a,b);off,g1,e1=step(off,F(1),a,b)
        assert f1==g1 and d1==e1==b*b
        on,f2,d2=step(on,F(-1),a,b);off,g2,e2=step(off,F(-1),a,b)
        assert d2==b*b-b**6>0 and e2==-b**6<0
        assert f2<0 and g2<0 and f2*f2>a*a/2 and g2*g2>a*a/2
        assert on[-1]==0 and off[-1]==b
        fixtures+=1
print('exact equal energy original inlet funded controls',fixtures,'PASS')
