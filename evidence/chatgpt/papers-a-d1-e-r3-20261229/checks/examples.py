"""Finite exact tests. Each assertion is a regression check, not a proof of a universal quantifier."""
from fractions import Fraction as F
from itertools import product,combinations
from math import prod,isqrt
from collections import Counter
if not __debug__: raise RuntimeError("Run without -O")
def lam(q,r,k):return F(r-q,(q+1)*(r-1))*(1-F(1,q**(2*k)))
def z(a): return 4*a*(1-a)
def tau(q,n):return sum((F(1,q**i) for i in range(n)),F(0))
def den(q):return 1-F(1,q)
def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def S(y):return [p for p in range(2,y+1) if prime(p)]
def rho(s):return prod((den(p) for p in s),start=F(1))
def phi(x,s):return sum(all(i%p for p in s) for i in range(1,int(x)+1))
def rest(x,s):return phi(x,s)-x*rho(s)
def trace(s,n):return prod((tau(q,n) for q in s),start=F(1))
def approx(x,s,n):return phi(x,s)-x/trace(s,n)
def zchecks():
 vals=[]
 for q in range(2,11):
  for r in range(q+1,19):
   u=F(r-q,(q+1)*(r-1))
   v=lam(q,r,1)
   assert lam(q,r,2)/v-1==F(1,q*q)
   assert q*q*v/(q-1)==1-F(q-1,r-1)
   for k in range(1,8):
    a=lam(q,r,k)
    assert 0<a<u<F(1,q+1)<=F(1,3)
    assert (1-2*a)**2==1-z(a) and 1-2*a>0
    assert a/u==den(q)*tau(q,2*k)
    assert z(u)-z(a)==4*u*(1-u-a)/q**(2*k)
    vals.append(a)
 for a,b in combinations(sorted(set(vals)),2):
  assert 4*abs(a-b)<=3*abs(z(a)-z(b))
 assert lam(2,4,1)==lam(3,9,1)==F(1,6)
 assert (lam(2,4,2),lam(3,9,2))==(F(5,24),F(5,27))
 assert z(lam(2,3,1))==F(7,16) and z(F(1,6))-z(F(1,8))==F(17,144)
 assert z(F(1,8))==z(F(7,8))
 print('A',len(vals),'angle instances,',len(set(vals)),'distinct. z(1/8)=7/16, z(1/6)-z(1/8)=17/144, large root rejected.')
def sieve():
 ntest=0
 for Y in range(1,10):
  for flags in product((False,True),repeat=Y-1):
   s=[q for q,flag in enumerate(flags,start=2) if flag]
   for n in range(2,10):
    D=1-rho(s)*trace(s,n)
    b=(1-F(1,Y))*F(1,2**(n-1))
    assert 0<=D<=b<F(1,2)
    assert D/(1-D)<=b/(1-b)
    if n==2 and all(flags):assert D==b
    ntest+=1
 count=0
 for y in range(16):
  s=S(y)
  for t in range(0,311,2):
   x=F(t,3)
   R=rest(x,s)
   if prime(y):assert R==rest(x,S(y-1))-rest(x/y,S(y-1))
   elif y>=1:assert R==rest(x,S(y-1))
   if y<=1:assert R==int(x)-x
   for n in (2,3,4,7):
    b=(1-F(1,max(1,y)))*F(1,2**(n-1))
    assert 0<=R-approx(x,s,n)<=x*rho(s)*b/(1-b)
    count+=1
 for x in range(2,401):
  y=isqrt(x)
  assert len(S(x))==phi(x,S(y))+len(S(y))-1
 s=S(5)
 assert (rest(F(100),s),rest(F(101),s))==(F(-2,3),F(1,15))
 assert approx(F(101),s,2)==F(-181,12)
 assert all(approx(F(101),s,n)<0 for n in range(2,9))
 assert approx(F(101),s,9)>0
 print('D1',ntest,'subsets/depths,',count,'interval comparisons, 399 prime count identities.')
 for n in (2,8,9):print('D1 X=101 y=5 N=',n,'rho H=',rho(s)*trace(s,n),'R_N=',approx(F(101),s,n),'R=1/15')
def experiment():
 for a,b,m in [(F(94800,5570000),F(63800,5860000),17145000),(F(99000,6130000),F(62200,6100000),18345000)]:
  print('E Table 1 alpha =',F(4,m)/(a*b),'= %.9f, inferred empty %.9f'%(float(F(4,m)/(a*b)),float(1-a-b+F(4,m))))
 print('E printed singles %.9f'%float(F(4,17145000)/(F(1703,100000)*F(109,10000))))
 n=0
 for size in range(1,13):
  for w in product('AB',repeat=size):
   c=Counter(zip(w,w[1:]))
   assert c['B','A']-c['A','B']==(w[-1]=='A')-(w[0]=='A')
   n+=1
 assert list(zip('ABA','BA')).count(('A','A'))==0 and 'ABA'[::2]=='AA'
 for d in range(2,22):
  b=F(1,d)
  assert b*b-b**6>0 and -b**6<0 and -b**3!=0
 t,t1=F(3,4),F(1,4)
 h=1-t1/4
 delta=t-t1
 r=-delta/2
 r1,h1=r+delta,h-delta/4
 assert r<0<r1 and (r+t*h,r/4+h)==(r1+t1*h1,r1/4+h1)
 print('E',n,'binary words. Two contrasts agree for opposite responses',r,r1,'at ratios',t,t1)
 print('E sign checks use scalar test values only. No detector simulation.')
zchecks()
sieve()
experiment()
print('PASS')
def multiply(p,q):
    a,b=p;c,d=q
    return (a*c+7*b*d,a*d+b*c)
def add(p,q):
    return tuple(x+y for x,y in zip(p,q))
def neg(p):
    return tuple(-x for x in p)
def ef():
    u,v=F(1),F(0)
    c=(F(-3,4),0)
    s=(0,F(1,4))
    x,y=(F(1),0),(F(-1),0)
    for k in range(400):
        assert u*u+7*v*v==1
        a,b=(u,v),(u,-v)
        assert x==a and y==neg(b)
        assert multiply(x,x)==multiply(a,a) and multiply(y,y)==multiply(b,b)
        assert add(multiply(x,x),multiply(y,y))==(2,0)
        x,y=add(multiply(c,x),neg(multiply(s,y))),add(multiply(s,x),multiply(c,y))
        u,v=(-3*u-7*v)/4,(u-3*v)/4
    for z in [F(i,40) for i in range(1,40)]:
        assert z*z-z**6>0>-z**6
    X,Y=F(15,32),F(1)
    answers=[]
    for z in (F(3,4),F(1,4)):
        r=(X-z*Y)/(1-z/4)
        h=Y-r/4
        assert (r+z*h,r/4+h)==(X,Y)
        answers.append(r)
    assert answers[0]<0<answers[1]
    print('E/F 400 exact states in Q(sqrt(7)), including startup. Debit signs 39 scalar checks.')
    print('E H.2 at (15/32,1) and ratios (3/4,1/4):',*answers)
def sharp():
    a,b=F(1,320),F(1,640)
    assert b<F(1,405)<a
    assert F(1,512)+F(1,19683)+F(1,1953125)<F(5,2048)<F(1,405)
    assert approx(F(101),S(5),1)<0
    assert all(approx(F(101),S(5),n)>0 for n in range(9,43))
    count=0
    for q in range(2,8):
        for j in range(6):
            leaves=[0]
            for k in range(10):
                choose=(k+j*j)%len(leaves)
                n=leaves.pop(choose)
                leaves.extend([n+1]*q)
                C=sum(F(1,q**(2*d)) for d in leaves)
                for N in (0,1,2,4,8):
                    raw=sum(F((q-1)*q**h,((q-1)*q**(d+h))**2) for d in leaves for h in range(N))
                    assert raw==q*C*(1-F(1,q**N))/(q-1)**2
                    count+=1
    print('D1 threshold n=9, cutoff certificate n=10. Adaptive omitted trace',count,'checks.')
    for N in range(2,40):
        assert F(1,2**N)==F(1,2**(N-1))*(1-F(1,2))
    print('D1 N=2..39 sharp at Y=2. Four labels A,B,C,D, window lengths 2,1,1.')
    assert 8*(1+F(1,8))==9 and 8/(1-F(1,8))==F(64,7)
ef()
sharp()
print('PASS all supplementary checks')
