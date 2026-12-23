from fractions import Fraction as Q
from itertools import product
from random import Random
r=Random(209)
lam=[Q(1,27),Q(1,9)]
e=[Q(1),Q(3)]
d=[l*(1-l)*E for l,E in zip(lam,e)]
def pair(x,y):return sum((a*b*c for a,b,c in zip(x,y,[e[0],d[0],e[1],d[1]])),Q(0))
def rotate(i,x):
 l=lam[i]; c=1-2*l; g=-2*(l-l*l)
 return (c*x[0]+g*x[1],2*x[0]+c*x[1])
def orbit(i,z,n):
 for _ in range(n): z=rotate(i,z)
 return z
count=0
for _ in range(600):
 u=tuple(Q(r.randrange(-12,13),r.randrange(1,9)) for _ in range(4)); z=tuple(Q(r.randrange(-12,13),r.randrange(1,9)) for _ in range(4)); times=[r.randrange(0,20) for _ in range(4)]
 v=orbit(0,u[:2],times[0])+orbit(1,u[2:],times[1]); w=orbit(0,z[:2],times[2])+orbit(1,z[2:],times[3]); assert pair(v,v)==pair(u,u);assert pair(w,w)==pair(z,z);count+=2
 # Model a finite edge projection in a rational orthogonal 2D chart: tail components share one omitted coordinate.
 for a,b in [(Q(3,5),Q(4,5)),(Q(5,13),Q(12,13)),(Q(8,17),Q(15,17))]:
  delta=max(a*a,b*b); x,y=v[:2]; U,V=w[:2]; tail=a*x+b*y; T=a*U+b*V
  assert tail*tail<=2*delta*(x*x+y*y);assert T*T<=2*delta*(U*U+V*V)
  assert (tail*T)**2<=(2*delta)**2*(x*x+y*y)*(U*U+V*V);count+=3
 # Orthogonal four-slot test with distinct tail fractions; joint error control stronger than assumed bound.
 D=Q(r.randrange(1,15),16); tails=[D*Q(r.randrange(17),16) for _ in range(4)]
 rpair=lambda x,y:sum((g*a*b*c for g,a,b,c in zip(tails,x,y,[e[0],d[0],e[1],d[1]])),Q(0))
 assert rpair(v,v)<=4*D*pair(u,u);assert rpair(w,w)<=4*D*pair(z,z);assert rpair(v,w)**2<=(4*D)**2*pair(u,u)*pair(z,z);count+=3
print('PASS',count,'exact rational fixture checks; coordinate comparison, not a reconstruction of actual edge exhaustion')
