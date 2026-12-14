from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd
import json
from sympy import symbols, expand

m=symbols('m'); p=2*m+1
s=2*m*(1-2*m*m); a=s-1; d=2*m**3
assert expand(a*(-(1+s+s*s))+d*4*(1-2*m*m)**3-1)==0
a=4*(p-1)-2*p**3; u0=-(m+1)**2; v0=(4-2*p*p)*(m+1)**2-p-2
assert expand(a*u0+p*v0-1)==0
A,D,U,V=symbols('A D U V')
assert expand(A*U*(1+D*V+(D*V)**2)+D**3*V**3-((A*U+D*V)*(1+D*V+(D*V)**2)-D*V-(D*V)**2))==0

bc=tc=0
for p in range(2,513):
    m=p//2
    if p%2==0:
        s=2*m*(1-2*m*m); a=s-1; d=2*m**3
        u=-(1+s+s*s); v=4*(1-2*m*m)**3
    else:
        a=4*(p-1)-2*p**3; d=p**3
        u0=-(m+1)**2; v0=(4-2*p*p)*(m+1)**2-p-2
        assert a*u0+p*v0==1
        u=u0*(1+p*v0+(p*v0)**2); v=v0**3
    assert Q(a,d)==4*Q(p-1,p**3)-2 and d>1 and a*u+d*v==1
    assert gcd(a,d)==1
    bc+=1
    prev,cur=2,a
    for k in range(1,65):
        assert gcd(cur,d)==1 and cur!=0 and cur!=2*d**k
        prev,cur=cur,a*cur-d*d*prev
        tc+=1

frame=deficit=split=0
for p in range(2,10):
    c=Q(p-1,p)
    V=[[Q(1) if i==j else -Q(1,p-1) for i in range(p)] for j in range(p)]
    basis=[[Q(int(i==j)-int(i==p-1)) for i in range(p)] for j in range(p-1)]
    def op(K,x): return [c*sum(x[j]*V[j][i] for j in K) for i in range(p)]
    for x in basis:
        assert op(range(p),x)==x
        for j in range(p):
            y=[a-x[j]*b for a,b in zip(x,V[j])]
            assert sum(y)==0 and y[j]==0 and c*sum(a*b for a,b in zip(y,V[j]))==0
            assert c*sum(a*a for a in x)==c*sum(a*a for a in y)+x[j]**2
            split+=1
        frame+=1
    for d in range(1,p):
        for K in combinations(range(p),d):
            col=[sum(V[j][i] for j in K) for i in range(p)]
            assert any(col)
            assert op(K,col)==[Q(p-d,p)*a for a in col]
            for j in K[1:]:
                x=[a-b for a,b in zip(V[j],V[K[0]])]
                assert op(K,x)==x
            for j in range(p):
                if j not in K:
                    assert col[j]==-Q(d,p-1)
            assert c*sum(a*a for a in col)==Q(d*(p-d),p-1)
            deficit+=1

scan=0
for N in range(1,9):
    e=Q(1,4*N); t=Q(1,2*N)
    for j in range(N):
        for errs in product([-e, e], repeat=N):
            w=[Q(int(i==j)) for i in range(N)]
            q=[x+y for x,y in zip(w,errs)]
            hits=[i for i in range(N) if q[i]>t]
            assert hits==[j] and w[hits[0]]>t-e
            scan+=1

ledger=0
for p in range(2,51):
    l=Q(p-1,p**3); a=1-8*l*(1-l); b2=1-a*a
    assert b2==16*l*(1-l)*(1-2*l)**2 and b2>0
    z=Q(1); loss=Q(0)
    for k in range(1,33):
        loss+=b2*z*z; z*=a
        assert z*z+loss==1
        ledger+=1
print(json.dumps(dict(symbolic_polynomials=3,bezout_arities=bc,trace_steps=tc,frame_basis_vectors=frame,orthogonal_splits=split,deficit_subsets=deficit,finite_scan_cases=scan,two_tick_ledger_steps=ledger,status='PASS'),indent=2))
