"""Finite exact cross-check of the b=0 contact. No floating point decisions."""
from fractions import Fraction as F
from collections import Counter
from itertools import product

class K:
    """a+b sqrt(7), with exact signs."""
    def __init__(self,a,b=0):
        self.a,self.b=F(a),F(b)
    def __add__(self,x):
        x=field(x)
        return K(self.a+x.a,self.b+x.b)
    __radd__=__add__
    def __neg__(self):
        return K(-self.a,-self.b)
    def __sub__(self,x):
        return self+(-x)
    def __rsub__(self,x):
        return (-self)+x
    def __mul__(self,x):
        x=field(x)
        return K(self.a*x.a+7*self.b*x.b,self.a*x.b+self.b*x.a)
    __rmul__=__mul__
    def __eq__(self,x):
        x=field(x)
        return self.a==x.a and self.b==x.b
    def __le__(self,x):
        y=field(x)-self
        if y.a>=0 and y.b>=0:
            return True
        if y.a<=0 and y.b<=0:
            return False
        return (y.a*y.a>=7*y.b*y.b) == (y.a>0)
    def __repr__(self):
        return f"({self.a} + ({self.b})sqrt(7))"

def field(x):
    return x if isinstance(x,K) else K(x)

def sq(x):
    return x*x

count=Counter()
def check(name,condition):
    if not condition:
        raise ArithmeticError(name)
    count[name]+=1

a=F(1,8)
q=K(0,F(-3,8))
w=F(63,64)
check('binary sheet',sq(a)+sq(q)==1 and sq(q)==w)

def run(r,u,stream,h0=0,v0=0):
    l,h,v=K(r),K(h0),K(v0)
    charge=sq(r)+sq(h0)+sq(v0)
    e=charge+sq(u)+sum(map(sq,stream))
    price=6*w+(16+4*w)*4*sq(u)*e
    phi0=4*w*(sq(h)+sq(v))+w*w*sq(h)
    noise=sq(h)+sq(v)+sum(map(sq,stream))
    cap=6*w+(16+4*w)*4*sq(e)
    bound=(4*w+w*w+2*cap)*noise
    spent=K(0)
    incoming=0
    tape=[]
    for i in stream:
        old=l
        phi=4*w*(sq(h)+sq(v))+w*w*sq(h)
        k=u*i
        c=(1-k*k)/(1+k*k)
        s=2*k/(1+k*k)
        l,j=c*l-s*h,s*l+c*h
        check('implicit midpoint',j-h==k*(old+l) and old-l==k*(h+j))
        d,v=a*j-q*v,q*j+a*v
        h,y=a*d-q*i,q*d+a*i
        check('recover bank',q*h==a*y-i)
        spent+=sq(y)
        incoming+=sq(i)
        tape.append(y)
        newphi=4*w*(sq(h)+sq(v))+w*w*sq(h)
        check('dissipation',newphi+2*w*sq(y)<=phi+price*sq(i))
        check('integral',newphi+2*w*spent<=phi0+price*incoming)
        check('all times',2*w*(spent+sq(h)+sq(v))<=bound and K(2*w*sq(r))<=2*w*sq(l)+bound)
        check('stock',sq(l)+sq(h)+sq(v)+spent==charge+incoming)
    return l,h,v,tape

zero=F(0)
for r,u in product((F(-2),zero,F(1),F(4)),(zero,F(-1),F(1),F(3))):
    for pair in product((F(-1),zero,F(1,3),F(1)),repeat=2):
        run(r,u,pair+(zero,zero),F(1,3),F(-1,5))
    for t in (F(-1),zero,F(1,3),F(1)):
        k=u*t
        l,h,v,ys=run(r,u,(zero,t)+(zero,)*4)
        check('debit',sq(l)+sq(2*k*r/(1+k*k))==sq(r))
        check('quiet entrance',ys[0]==0)
        if k==1:
            check('full',l==0)
            first=run(r,u,(t,-t)+(zero,)*4)[3]
            second=run(r,u,(t,t)+(zero,)*4)[3]
            check('phase',first[0]==second[0] and sq(first[1])-sq(second[1])==4*q*q*q*r*a*t)
for power in range(6):
    n=2**power
    stream=[]
    for j in range(n):
        stream.append(F(n,n*n+j*(j+1)))
    x,y=F(1),F(0)
    for k in stream:
        c,s=(1-k*k)/(1+k*k),2*k/(1+k*k)
        x,y=c*x-s*y,s*x+c*y
    check('meter',x==0 and y==1)
    run(F(1),F(1),tuple(stream)+(zero,)*3)
for t in (zero,F(1,2),F(1),F(-1),F(2)):
    l,h,v,out=run(F(1),F(1),(t,zero))
    print('pulse',t,'remaining',sq(l),'first output',sq(out[0]))
print('exact Q(sqrt(7)) checks',sum(count.values()),dict(count))
