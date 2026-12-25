from fractions import Fraction as F
from itertools import product
# Exact Q(sqrt(7)), pair representation.
def add(x,y): return x[0]+y[0],x[1]+y[1]
def neg(x): return -x[0],-x[1]
def mul(x,y): return x[0]*y[0]+7*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def q(x): return F(x),F(0)
def nonneg(x):
 a,b=x
 if a>=0 and b>=0:return True
 if a<0 and b<0:return False
 if a>=0:return a*a>=7*b*b
 return 7*b*b>=a*a
def floor(x):
 j=0
 while nonneg(add(x,q(-j-1))):j+=1
 assert nonneg(add(x,q(-j)))
 return j
def sq(x):return mul(x,x)
eta=F(81,337)
c=(-F(3,4),F(0)); z=(F(0),F(1,4))
x,y=q(1),q(-1)
acc=[q(0),q(0)]
marks=[]
for i in range(3):
 w=[mul(q(F(1,2)),sq(x)),mul(q(F(1,2)),sq(y))]
 assert add(*w)==q(1)
 before=[floor(v) for v in acc]
 early=[floor(add(v,mul(q(eta),d))) for v,d in zip(acc,w)]
 acc=[add(v,d) for v,d in zip(acc,w)]
 full=[floor(v) for v in acc]
 late=[f-e for f,e in zip(full,early)]
 marks.append((before,early,full,late))
 print(i,'weights',w,'before',before,'early',early,'full',full,'late',late)
 assert sum(f-b for f,b in zip(full,before))==(i>0)
 if i==0: assert all(nonneg(d) and d!=q(0) for d in w)
 if i in (1,2):assert late==[0,1]
 x,y=add(mul(c,x),neg(mul(z,y))),add(mul(z,x),mul(c,y))
values=[F(n,d) for n in range(-5,6) for d in (1,2,3)]
cases=0
for r,u,t in product(values,repeat=3):
 k=u*t
 R=r*(1-k*k)/(1+k*k); S=r*(2*k)/(1+k*k)
 assert R*R+S*S==r*r
 assert (R==0)==(r==0 or k*k==1)
 assert R==r*(1-(-k)**2)/(1+(-k)**2)
 assert -S==r*(-2*k)/(1+k*k)
 assert (r*r+u*u+t*t)==(R*R+S*S+u*u+t*t)
 cases+=1
print('Exact signed/contact/supply checks:',cases)
print('PASS')
