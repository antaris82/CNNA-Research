from fractions import Fraction as Q
import cmath, math
def add(a,b):return(a[0]+b[0],a[1]+b[1])
def neg(a):return(-a[0],-a[1])
def sub(a,b):return add(a,neg(b))
def mul(a,b):return(a[0]*b[0]-a[1]*b[1],a[1]*b[0]+a[0]*b[1])
def norm(a):return a[0]*a[0]+a[1]*a[1]
def conj(a):return(a[0],-a[1])
def scale(x,a):return(x*a[0],x*a[1])
def unit(t):return((1-t*t)/(1+t*t),2*t/(1+t*t))
def inv(a):return scale(1/norm(a),conj(a))
U=(Q(1),Q(0));O=(Q(0),Q(0));D=(Q(16),Q(-8));Z=(Q(4,5),Q(2,5));tests=0
def check(x):
 global tests
 assert x
 tests+=1
check(mul(D,Z)==(Q(16),Q(0)))
for r in [Q(j,k) for k in range(2,12) for j in range(1,k)]:
 for u in [unit(Q(j,k)) for k in range(1,5) for j in range(-4,5)]:
  q=scale(r,mul(u,u));qN=U;f=O
  for n in range(0,13):
   h=sub(U,qN);s=r**n
   check(norm(qN)==s*s)
   for S in (Q(1),Q(4),Q(25)):
    d=scale(S,sub(U,q));e=scale(S*(1-r),U)
    leading=mul(Z,h);err=sub(f,leading)
    check(mul(d,f)==mul(e,h))
    check(mul(D,err)==add(mul(sub(D,d),f),mul(sub(e,(Q(16),Q(0))),h)))
    check(norm(sub(Z,leading))==norm(Z)*s*s)
    v=scale(1-r,inv(sub(U,q)))
    check(sub(v,f)==mul(v,qN))
    check(norm(sub(v,f))==norm(v)*s*s)
    check(norm(sub(v,f))<=s*s)
    for init in (U,unit(Q(1,2)),unit(Q(-2,3))):
     phase=mul(init,init)
     signed=mul(phase,f)[1]
     lead=mul(phase,leading)[1]
     check(signed-lead==mul(phase,err)[1])
     check((mul(phase,v)[1]-signed)**2<=norm(v)*s*s)
     check((mul(phase,Z)[1]-lead)**2<=norm(Z)*s*s)
   f=add(f,scale(1-r,qN));qN=mul(qN,q)
print('Exact rational identities checked:',tests)
def rotor(P):
 l=(P-1)/P**3
 return cmath.exp(-4j*math.asin(math.sqrt(l)))
print('Floating native rotor examples, not kernel evidence:')
for P in (8,32,128,512,2048):
 a=rotor(P);u=rotor(P+1)*a.conjugate();r=a.real**2;q=r*u*u
 for n in (0,1,P,P*P//4,P*P):
  h=1-q**n
  f=(1-r)*h/(1-q)
  leading=complex(.8,.4)*h
  print(P,n,'survival',r**n,'observed gap',f.imag,'error',abs(f-leading))
