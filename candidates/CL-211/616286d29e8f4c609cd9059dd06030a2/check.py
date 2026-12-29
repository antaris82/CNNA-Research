from fractions import Fraction as F
from itertools import product
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def diff(a,b):return tuple(x-y for x,y in zip(a,b))
def column(A,i):return tuple(row[i] for row in A)
def transpose(A):return tuple(zip(*A))
def mm(A,B):return tuple(tuple(dot(a,b) for b in zip(*B)) for a in A)
def matrix(a,b,J,K):return tuple(tuple(a*x+b*y for x,y in zip(j,k)) for j,k in zip(J,K))
J=((0,-1,0,0),(1,0,0,0),(0,0,0,-1),(0,0,1,0))
K=((0,0,-1,0),(0,0,0,1),(1,0,0,0),(0,-1,0,0))
I=tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
ncols=0
for dn in range(1,21):
 for ia,ib in product(range(-dn,dn+1),repeat=2):
  a,b=F(ia,dn),F(ib,dn)
  if a*a+b*b>1:continue
  S=matrix(a,b,J,K)
  assert mm(transpose(S),S)==tuple(tuple((a*a+b*b)*v for v in row) for row in I)
  assert all(S[i][j]==-S[j][i] for i,j in product(range(4),repeat=2))
  for i in range(4):
   e=diff(column(S,i),column(J,i))
   assert dot(e,e)<=2*(1-a)
   ncols+=1
assert ncols>100
nclock=0
for q in range(2,1025):
 l=F(q-1,q**3);h2=l*(1-l);c=2*l-1;s2=4*h2
 C=c*c-s2;S2=4*c*c*s2;chord2=2*(1-C)
 assert 0<l<=F(1,8) and c<0 and C>=0 and S2>0
 assert C*C+S2==1 and chord2==16*h2 and q*q*S2>1 and S2<=F(16,q*q)
 nclock+=1
nalias=0
for p in (F(1,3),F(1),F(22,7),F(17)):
 for j in range(1,20):
  theta=p*F(j,20)
  for k in range(-25,26):
   phase=theta+2*p*k
   assert ((-p<phase<p)==(k==0))
   for d in (F(1,100),F(1,10),F(1),F(10)):
    w=phase/d
    for M in (F(1,3),F(1),F(7),F(20)):
     if -M<=w<=M and M*d<p:assert k==0
     nalias+=1
print(f'PASS {ncols} skew-contraction columns; {nclock} rational adjacent spectra/chord signs; {nalias} bounded signed-branch cases')
