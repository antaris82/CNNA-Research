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
