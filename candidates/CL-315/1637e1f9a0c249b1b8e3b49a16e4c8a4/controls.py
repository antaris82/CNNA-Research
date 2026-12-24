from fractions import Fraction as F
checks=0
def ck(x):
 global checks
 assert x
 checks+=1
def mul(z,w):return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def turn(x):return ((1-x*x)/(1+x*x),2*x/(1+x*x))
def gap(z,w):return sum((a-b)**2 for a,b in zip(z,w))
def amp(k,j):
 e=F(1,2**k); return e/(1+j*(j+1)*e*e)
# Actual scalar quarter-turn blocks (named-carrier existence is Lean).
z=(F(1),F(0)); price=F(0); first=F(0); second=F(0); j=0
for k in range(8):
 n=2**k; start=z; p0=price
 for i in range(n):
  f=amp(k,i); z=mul(turn(f),z); price+=f*f; first+=(j+1)*f*f; second+=(j+1)**2*f*f; j+=1
  ck(z==mul(turn(F(i+1,n)),start)); ck(f*f<=F(1,n*n));ck(sum(v*v for v in z)==1)
 ck(z==(-start[1],start[0]));ck(price-p0<=F(1,n));ck(price<=2)
# Neu: sparse fixed input across two successive nested groups, no reset.
z=(F(1),F(0)); price=first=second=F(0); j=0
for k in range(3):
 start=z; first0=first; second0=second
 for i in range(2**k):
  a=2**k-1+i; n=2**a; g=k+a
  for l in range(n):
   f=amp(g,i*n+l); j0=2**a-1+l
   ck(j==j0); ck(f*f<=F(1,n*n)); z=mul(turn(f),z); price+=f*f; first+=(j+1)*f*f; second+=(j+1)**2*f*f; j+=1
   ck(z==mul(turn(F(i*n+l+1, 2**g)),start));ck(first<=4)
 ck(z==(-start[1],start[0]));ck(first-first0<=F(2,2**k));ck(second-second0>=F(1,4));ck(price<=first)
# Exact scalar occupation-gap inequality and its sum-of-squares identity.
for i in range(-18,19):
 for j in range(-18,19):
  z,w=turn(F(i,11)),turn(F(j,11)); a,b=z;c,d=w
  p=a*c+b*d;q=b*c-a*d;r=a*c-b*d;t=b*c+a*d;delta=b*b-d*d
  ck(q*t==delta);ck(gap(z,w)==delta*delta+(1-p)**2+(q*r)**2);ck(delta*delta<=gap(z,w))
# Analytical weaker weight comparator; not a native named-state realization.
def weight(j):
 k=(j+1).bit_length()-1
 return 2**k*(k+1)*(k+2)
def tail(j):
 k=(j+1).bit_length()-1
 return F(1,k+1)-F(j-(2**k-1),weight(j))
for j in range(4096):
 ck(tail(j)-tail(j+1)==F(1,weight(j)));ck(weight(j)<=3*(j+1)**2)
for d in range(0,128,3):
 z=(F(1),F(0)); M=F(0)
 for j in range(d,d+12):
  f=F((-1)**j,weight(j));z=mul(turn(f),z);M+=weight(j)*f*f
  ck(gap(z,(F(1),F(0)))<=4*M*tail(d))
for k in range(1,24):
 j=2**k-1;f=F(1,2**k)
 ck((j+1)**2*f*f==1)
 # weighted sum through k is 14-(k²+7k+14)/2**k
 ck(sum(F(weight(2**i-1),2**(2*i)) for i in range(1,k+1))==14-F(k*k+7*k+14,2**k))
print('exact rational scalar checks:',checks)
