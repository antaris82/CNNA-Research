from fractions import Fraction as F
from itertools import product
from collections import Counter
n=Counter()
def check(k,ok):
 assert ok,k
 n[k]+=1
def le(a,b):return all(x<=y for x,y in zip(a,b))
def join(a,b):return tuple(max(x,y) for x,y in zip(a,b))
def interval(a,b):return (b[0]-a[0])*(b[1]-a[1])
def future(a,b):return le(a[:2],b[:2]) and (b[2]-a[2])**2+(b[3]-a[3])**2<=interval(a[:2],b[:2])
def coord(a):u,v,y,z=map(F,a);return (u+v)/2,(u-v)/2,y,z
def sq(a,b):
 x=coord(a);y=coord(b);return (y[0]-x[0])**2-sum((v-u)**2 for u,v in zip(x[1:],y[1:]))
def boost(a,r):return r*a[0],a[1]/r,*a[2:]
def swap(a):t,x,y,z=coord(a);return t+y,t-y,x,z
def lab2(a):return boost(swap(a),F(1,2))
for d,u in product(range(64),repeat=2):
 H=u-d;R=u+d
 check('height/Green defect R-H',R-H==2*d)
 check('square defect',H*H-R*R==-4*d*u)
 check('oriented equality iff no down', (R==H)==(d==0))
 check('null alone not orientation',(H*H-R*R==0)==(d==0 or u==0))
A=list(product(range(-2,3),repeat=2))
for a,b,z in product(A,repeat=3):
 check('joint least common future 1+1',(le(a,z) and le(b,z))==le(join(a,b),z))
for a,b in product(A,repeat=2):
 for r in [F(1,3),F(1,2),F(1),F(2),F(3)]:
  check('positive axial boost order',le(a,b)==le(boost(a,r),boost(b,r)))
  check('interval invariant',interval(a,b)==interval(boost(a,r),boost(b,r)))
  check('join equivariant',join(boost(a,r),boost(b,r))==boost(join(a,b),r))
# 1+1 window distinction, exhaustive small-window start/end.
B=list(product(range(3),repeat=2));windows=[(a,b,[x for x in B if le(a,x) and le(x,b)]) for a,b in product(B,repeat=2) if le(a,b)]
for (a,b,ab),(c,d,cd),z in product(windows,windows,B):
 check('possible start',any(le(x,z) and le(y,z) for x,y in product(ab,cd))==le(join(a,c),z))
 check('complete end',all(le(x,z) and le(y,z) for x,y in product(ab,cd))==le(join(b,d),z))
# 3+1 supplied coordinates: futures, square and coordinate equivalence.
E=list(product(range(-1,2),repeat=4))
for a,b in product(E,repeat=2):
 check('future t and signed square',future(a,b)==(coord(a)[0]<=coord(b)[0] and sq(a,b)>=0))
 check('swap preserves square',sq(a,b)==sq(swap(a),swap(b)))
 for r in [F(1,2),F(2)]:
  check('axial boost preserves square',sq(a,b)==sq(boost(a,r),boost(b,r)))
  check('axial boost preserves future',future(a,b)==future(boost(a,r),boost(b,r)))
 check('second lab preserves future',future(a,b)==future(lab2(a),lab2(b)))
L=(0,3,0,0);R=(3,0,0,0);M=(3,3,0,0);N=(4,4,2,0)
check('axial meeting common',future(L,M) and future(R,M))
check('offset meeting common',future(L,N) and future(R,N))
check('axial meeting not predecessor offset',not future(M,N) and sq(M,N)==-3)
check('first lab minimum witness',coord(M)[0]==3 and coord(N)[0]==4)
check('second lab reverses minimum',coord(lab2(M))[0]==F(15,4) and coord(lab2(N))[0]==F(7,2))
# Exact finite sampled common-future candidates; native theorem, not this grid, proves no least globally.
for z in product(range(3,8),range(3,8),range(-3,4),range(-3,4)):
 if future(L,z) and future(R,z):
  check('first lab lower bound',coord(z)[0]>=3)
  check('first lab uniqueness check',(coord(z)[0]==3)==(z==M))
  check('no predecessor both meetings sample',not (future(z,M) and future(z,N)))
# Positive rays, same transverse pairing for scaling; physical energy not inferred.
for a in [F(i,j) for i in range(1,20) for j in range(1,12)]:
 k=(a,a,0,0) # in Cartesian t,x,y,z
 check('null ray scaled',k[0]**2-k[1]**2==0 and a>0)
 for y,z in product(range(-2,3),repeat=2):
  # add a ray gauge, transverse coordinates stay equal and signed transverse square unchanged
  x=(a,a,F(y),F(z));check('ray gauge',x[0]**2-x[1]**2-x[2]**2-x[3]**2==-y*y-z*z)
for k,v in n.items():print(k,v)
print('PASS',sum(n.values()),'exact finite rational controls; analytical checks, not Lean proof or physical evidence')
