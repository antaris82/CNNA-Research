from fractions import Fraction as Q
from dataclasses import dataclass
if not __debug__:
    raise RuntimeError("run without -O")

def control(P):
    lam=Q(P-1,P**3)
    a=1-8*lam*(1-lam)
    q2=16*lam*(1-lam)*(1-2*lam)**2
    assert a*a+q2==1 and a>0 and q2>0

    @dataclass(frozen=True)
    class X:
        r: Q
        s: Q=Q(0)
        def __add__(self, other):
            return X(self.r+other.r,self.s+other.s)
        def __neg__(self):
            return X(-self.r,-self.s)
        def __mul__(self, other):
            return X(self.r*other.r+self.s*other.s*q2,self.r*other.s+self.s*other.r)
    z,o,two,aa,q=X(Q(0)),X(Q(1)),X(Q(2)),X(a),X(Q(0),Q(1))
    u=('bank',0)
    def val(v,k): return v.get(k,z)
    def prune(v): return {k:x for k,x in v.items() if x!=z}
    def energy(v): return sum((x*x for x in v.values()),z)
    def add(v,k,x):
        w=dict(v)
        w[k]=val(v,k)+x
        return prune(w)
    def contact(v,arm):
        bank,slot=val(v,u),val(v,(arm+'o',0))
        w={k:x for k,x in v.items() if k!=u and k[0] not in (arm+'o',arm+'i')}
        w[u]=aa*bank+ -(q*slot)
        w[(arm+'o',1)]=q*bank+aa*slot
        w[(arm+'o',0)]=val(v,(arm+'i',0))
        for (port,j),x in v.items():
            if port==arm+'o' and j>0: w[(port,j+1)]=x
            elif port==arm+'i' and j>0: w[(port,j-1)]=x
        w=prune(w)
        assert energy(v)==energy(w)
        return w
    def backward(v):
        w={}
        for (port,j),x in v.items():
            if port=='lo':
                w[('li',0) if j==0 else ('lo',j-1)]=x
            elif port=='li':
                w[('li',j+1)]=x
            else:
                w[(port,j)]=x
        assert energy(v)==energy(w)
        return w
    def turn(v): return contact(contact(backward(v),'l'),'r')
    def source(x,y,t):
        v=prune({u:x,('li',0):y,('li',1):t})
        assert all(k[0] not in ('lo','ro') for k in v)
        return v
    def capture(v):
        for _ in range(3):v=contact(v,'l')
        return v
    def label(v):return val(v,('lo',2))*val(v,('lo',3))
    def fresh(v):return val(v,('ro',1))
    def stable(v,n=12):
        l=label(v)
        for _ in range(n):
            v=turn(v)
            assert label(v)==l
        return v

    v=source(o,z,o)
    assert label(stable(v))==z
    plus,minus=capture(source(o,two*q,o)),capture(source(o,-(two*q),o))
    assert energy(plus)==energy(minus)
    assert label(plus)==X(3*a*q2) and label(minus)==X(-a*q2)
    stable(plus);stable(minus)
    v,w=capture(source(o,z,o)),capture(source(o,z,-o))
    assert energy(v)==energy(w) and label(v)==label(w)==aa*q*q
    assert fresh(turn(v))+ -fresh(turn(w))== -(two*two*aa*q*q)
    assert fresh(turn(add(v,('lo',2),o)))==fresh(turn(v))
    assert fresh(turn(add(v,('lo',1),o)))+ -fresh(turn(v))== -(q*q)
    assert label(turn(add(v,('lo',1),o)))==label(v)
    u0=(q+q)*aa
    t0=aa*aa*(aa*aa+ -(q*q))
    v=capture(source(u0,z,t0))
    assert val(v,u)==aa*aa*q and val(v,('lo',1))==aa*aa*aa
    assert label(v)==X(4*a**3*q2**2)
    v1=turn(v);v2=turn(v1)
    assert fresh(v1)==z and val(v1,('lo',1))==aa*aa
    assert fresh(v2)==X(-a*a*q2)
    assert label(v)==label(v1)==label(v2)!=z
    assert aa*label(v)==two*two*fresh(v2)*fresh(v2)
    stable(v)

for P in range(2,129):
    control(P)
print('PASS: 127 exact CL-104 arities; symbolic quadratic coefficients, source marks, tail edits, phase pairs, dark/regenerated competitor, energy and 12 return epochs')
print('Finite coefficient/transport control only; the Lean source provides the actual geometric binding.')
