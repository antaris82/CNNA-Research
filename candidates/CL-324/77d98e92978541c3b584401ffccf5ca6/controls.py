from fractions import Fraction as R
from dataclasses import dataclass
@dataclass(frozen=True)
class Q:
    a:R
    b:R=R(0)
    def __add__(self,o):
        o=coerce(o);return Q(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self):return Q(-self.a,-self.b)
    def __sub__(self,o):return self+-coerce(o)
    def __rsub__(self,o):return coerce(o)+-self
    def __mul__(self,o):
        o=coerce(o);return Q(self.a*o.a+7*self.b*o.b,self.a*o.b+self.b*o.a)
    __rmul__=__mul__
    def __pow__(self,k):
        out=Q(R(1))
        for _ in range(k):out=out*self
        return out
    def sign(self):
        if self.a>=0 and self.b>=0:return (self.a>0 or self.b>0)
        if self.a<=0 and self.b<=0:return -(self.a<0 or self.b<0)
        d=self.a*self.a-7*self.b*self.b
        x=(d>0)-(d<0)
        return x if self.a>0 else -x
    def __lt__(self,other):return (self-coerce(other)).sign()<0
    def __le__(self,other):return (self-coerce(other)).sign()<=0
def coerce(x):return x if isinstance(x,Q) else Q(R(x))
zero,one=coerce(0),coerce(1)
def clamp(x):return min(one,max(zero,x))
def fraction(x):
    z=clamp(x);return z*(2-z)
def floor(v):
    # independent exact cumulative-dose floor, not the remainder recurrence
    lo,hi=0,1
    while coerce(hi)<=v:hi*=2
    while hi-lo>1:
        j=(lo+hi)//2
        if coerce(j)<=v:lo=j
        else:hi=j
    return lo
eta=R(81,337)
x,y=R(1),R(0)
totals=[zero,zero];rests=[zero,zero];count=[0,0]
checks=0;starts=0
gains=[(coerce(k),coerce(g)) for k in (R(3,2),R(2),R(3)) for g in (R(1),R(2),R(5,2))]
gains.append((Q(R(2),-R(1,10)),Q(R(1),R(1,10))))
for n in range(64):
    cs=x*x-7*y*y;sn=2*x*y
    for i in range(2):
        sgn=1 if i==0 else -1
        w=Q(R(1,2),sgn*x*y)
        before=totals[i]
        for early,f,inc in ((True,eta,eta),(False,R(1),1-eta)):
            dose=before+f*w
            profile=Q(R(n,2)+f/2,sgn*(-R(3,28)+R(3,28)*cs+(f/2-R(1,4))*sn))
            assert dose==profile;checks+=1
            count_now=floor(dose);event=count_now>count[i]
            r=rests[i]+inc*w;step=one<=r
            assert step==event
            rests[i]=r-(one if step else zero)
            assert rests[i]==dose-count_now;checks+=2
            v=rests[i] if event else zero
            assert (zero<v)==step and v<one;checks+=2
            if event:starts+=1
            for k,g in gains:
                lam=1+2*k
                l=fraction(g*v)
                for m in range(4):
                    actual=zero<v and l<one
                    inner=zero<v and 2*(lam**m)*g*v<one
                    outer=zero<v and (k-1)*(lam**m)*v<lam
                    assert not inner or actual
                    assert not actual or outer
                    checks+=2
                    l=1-(1-l)*(1-clamp(k*l))**2
            count[i]=count_now
            totals[i]=dose
    x,y=-R(3,4)*x-R(7,4)*y,R(1,4)*x-R(3,4)*y
print(f'PASS {checks} exact independent quadratic controls; {starts} actual contacts starting in 64 blocks, all arm/contact types; 10 gain pairs, 4 horizons, no probabilistic or limiting conclusion inferred')
