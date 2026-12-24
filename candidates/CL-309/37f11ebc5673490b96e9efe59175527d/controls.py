"""Finite exact comparison in Q(sqrt(7)); not a Lean premise."""
from fractions import Fraction as Q
from dataclasses import dataclass
@dataclass(frozen=True)
class K:
    a: Q
    b: Q=Q(0)
    def __add__(x,y): return K(x.a+y.a,x.b+y.b)
    def __neg__(x): return K(-x.a,-x.b)
    def __sub__(x,y): return x+-y
    def __mul__(x,y): return K(x.a*y.a+7*x.b*y.b,x.a*y.b+x.b*y.a)
    def scale(x,k): return K(x.a*k,x.b*k)
    def sign(x):
        if not x.b: return (x.a>0)-(x.a<0)
        if not x.a: return (x.b>0)-(x.b<0)
        sa=(x.a>0)-(x.a<0); sb=(x.b>0)-(x.b<0)
        if sa==sb:return sa
        v=x.a*x.a-7*x.b*x.b
        assert v
        return sa if v>0 else sb
Z=K(Q(0)); U=K(Q(1)); half=Q(1,2)
c,d=K(Q(-3,4)),K(Q(0),Q(1,4))
assert c*c+d*d==U
N=360
# Independently step actual port coordinates x,y and accumulate squared readings.
x,y=U,-U
a,b=Z,Z
A,B=[a],[b]
z,w=U,Z
phase=[(z,w)]
checks=0
for n in range(1,N+1):
    a=a+(x*x).scale(half); b=b+(y*y).scale(half)
    A.append(a); B.append(b)
    z,w=c*z-d*w,d*z+c*w
    phase.append((z,w))
    x,y=c*x-d*y,d*x+c*y
    assert a+b==K(Q(n))
    assert x*x+y*y==K(Q(2))
    assert (x,y)==(z+w,w-z)
    # Independent prefix formula from the marked orbit.
    prev=phase[n-1][1].b; curr=w.b
    margin=K(Q(0),2*prev*curr)
    assert a-K(Q(n,2))==margin
    assert b-K(Q(n,2))==-margin
    checks+=5
D=[a-K(Q(n,2)) for n,a in enumerate(A)]
assert D[1]==Z and D[2]==K(Q(0),Q(-3,16)) and D[3]==K(Q(0),Q(-15,64))
assert (D[2]+D[3]+U).sign()<0
checks+=4
def cells(vals,T):
    result=[]; k=0
    for v in vals:
        while (v-K(T*(k+1))).sign()>=0:k+=1
        assert (v-K(T*k)).sign()>=0 and (v-K(T*(k+1))).sign()<0
        result.append(k)
    return result
def dif(x):return [b-a for a,b in zip(x,x[1:])]
pairs=[(Q(1),Q(1)),(Q(2),Q(3)),(Q(1,3),Q(1,2)),(Q(9,10),Q(9,8)),
       (Q(3,4),Q(3,2)),(Q(5,6),Q(5,4)),(Q(7,8),Q(7,6)),(Q(11,10),Q(11,12))]
a1,b1=cells(A,Q(1)),cells(B,Q(1))
assert [a+b for a,b in zip(a1,b1)]==[0]+list(range(N));checks+=N+1
for X,Y in pairs:
    a,b=cells(A,X),cells(B,Y); la,lb=dif(a),dif(b)
    δ=[u+v for u,v in zip(la,lb)]
    checks+=2*(N+1)
    if (X,Y)==(1,1):assert δ==[0]+[1]*(N-1)
    else:assert any(t!=1 for t in δ[1:])
    if X==2 and Y==3:
        assert all(not(u and v) for u,v in zip(la,lb))
        assert a==[u//2 for u in a1] and b==[v//3 for v in b1]
        assert all(0 in δ[k:k+3] for k in range(N-2))
        checks+=N+2*(N+1)+N-2
    if X==Q(1,3) and Y==Q(1,2):assert any(u>1 or v>1 for u,v in zip(la,lb))
    print('prices',X,Y,'zero',δ.count(0),'unit',δ.count(1),'multi',sum(t>1 for t in δ),'both',sum(bool(u and v) for u,v in zip(la,lb)))
# Integer thinning no simultaneous increments and a pause in each consecutive triple.
for p in range(2,8):
    for q in range(2,8):
        x=[v//p for v in a1];y=[v//q for v in b1]
        assert x==cells(A,Q(p)) and y==cells(B,Q(q));checks+=2*(N+1)
        da,db=dif(x),dif(y)
        assert all(not(u and v) for u,v in zip(da,db))
        assert all(any(da[j]+db[j]==0 for j in range(k,k+3)) for k in range(N-2))
        checks+=N+N-2+2*(N+1)
print('exact finite checks',checks,'at',N,'blocks; no universal or physical conclusion from fixtures')
