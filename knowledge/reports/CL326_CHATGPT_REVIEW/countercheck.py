from fractions import Fraction as F
from itertools import product

def dot(x,y): return sum(a*b for a,b in zip(x,y))
def scale(a,x): return tuple(a*b for b in x)
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return add(x,scale(-1,y))
def refl(n,x): return sub(x,scale(2*dot(n,x)/dot(n,n),n))
def norm(x): return dot(x,x)
L=(F(1),F(0),F(0),F(0),F(0),F(0)); K=(F(0),F(1),F(0),F(0),F(0),F(0)); P=(F(0),F(0),F(1),F(0),F(0),F(0)); J=(F(0),F(0),F(0),F(1),F(0),F(0))
def contrast(x): return (dot(add(P,J),x)**2-dot(sub(P,J),x)**2)/4
def execution(x,reverse=False):
    n=add(L,scale(contrast(x),K))
    return refl(L,refl(n,x)) if reverse else refl(n,refl(L,x))
values=tuple(map(F,['-3','-1/2','0','2/3','5/2'])); tested=0; different=0; silent=0
for x in product(values,repeat=6):
    y,z=execution(x),execution(x,True)
    v=x[2]*x[3]; d=1+v*v; c=(1-v*v)/d; s=2*v/d
    assert contrast(x)==v
    assert y==(c*x[0]-s*x[1],s*x[0]+c*x[1],*x[2:])
    assert z==(c*x[0]+s*x[1],-s*x[0]+c*x[1],*x[2:])
    assert norm(y)==norm(x)==norm(z)
    assert execution(y,True)==x and execution(z)==x
    if x[3]==0:assert y==z==x;silent+=1
    if y!=z:different+=1
    tested+=1
pair=0; opposite=0
for r,t,a,b in product(values,repeat=4):
    if t==0:continue
    x=(r,F(0),1/t,t,a,b); z=(r,F(0),1/t,-t,a,b)
    y,w=execution(x),execution(z)
    assert norm(sub(x,z))==4*t*t
    assert norm(sub(y,w))==4*t*t+4*r*r
    assert norm(x)==r*r+1/(t*t)+t*t+a*a+b*b
    assert y[1]==r and w[1]==-r and execution(x,True)[1]==-r
    assert y[1]**2==execution(x,True)[1]**2
    if r!=0:assert norm(sub(y,w))>norm(sub(x,z));opposite+=1
    pair+=1
print('full independent rational fixtures',tested,'silent',silent,'distinct order',different)
print('fixed exterior signed pairs',pair,'strict obstruction',opposite)
print('PASS: independent comparison only, not a proof of native carrier or physical selection')
