from fractions import Fraction as Q
from itertools import product, combinations
import math, json

subset_count=0
for p in range(2,11):
    G=[[Q(1) if i==j else -Q(1,p-1) for j in range(p)] for i in range(p)]
    for k in range(1,p):
        for K0 in combinations(range(p),k):
            K=set(K0); L=set(range(p))-K; r=len(L)
            z=[sum(G[i][j] for i in L) for j in range(p)]
            assert all(z[j]==(-Q(r,p-1) if j in K else Q(k,p-1)) for j in range(p))
            assert sum(z[j] for j in L)==Q(r*k,p-1)
            energy=sum(v*v for v in z)
            assert energy==Q(p*r*k,(p-1)**2)
            assert all(z[j]**2/energy==(Q(r,p*k) if j in K else Q(k,p*r)) for j in range(p))
            assert sum(z[j]**2 for j in K)/energy==Q(r,p)
            if k==1:
                j=next(iter(K)); assert z==[-v for v in G[j]]
            subset_count+=1

balanced_count=0; deficit_count=0
for p in range(2,9):
    c=Q(p-1,p)
    vs=[[Q(1) if i==j else -Q(1,p-1) for i in range(p)] for j in range(p)]
    for head in product(range(-1,2),repeat=p-1):
        x=list(map(Q,head))+[-sum(head)]
        j=p-1; a=x[j]; y=[t-a*v for t,v in zip(x,vs[j])]
        assert y[-1]==0 and sum(y)==0
        assert c*sum(v*t for v,t in zip(vs[j],y))==0
        assert c*sum(t*t for t in x)==c*sum(t*t for t in y)+a*a
        assert all(sum(c*x[k]*vs[k][i] for k in range(p))==x[i] for i in range(p))
        weights=[c*t*t for t in x]
        assert sum(weights)==c*sum(t*t for t in x)
        if p>=3:
            assert c*sum(t*t for t in y)==Q((p-1)**2,p*(p-2))*Q(p-2,p-1)*sum(t*t for t in y[:-1])
        balanced_count+=1
    for k in range(1,p):
        for K0 in combinations(range(p),k):
            K=set(K0); z=[sum(vs[j][i] for j in K) for i in range(p)]
            def D(x): return [c*sum(x[j]*vs[j][i] for j in K) for i in range(p)]
            assert D(z)==[Q(p-k,p)*v for v in z]
            if k>1:
                for i in K0[1:]:
                    y=[a-b for a,b in zip(vs[i],vs[K0[0]])]; assert D(y)==y
            deficit_count+=1

ledger_count=0
for q in range(2,20):
    c=Q(q*q-1,q*q+1); s=Q(2*q,q*q+1)
    a=c*c-s*s; b=2*c*s
    for x in [Q(1),Q(-2),Q(3,5)]:
        y=x; out=Q(0); u,v=x,Q(0)
        for n in range(1,13):
            out+=(b*y)**2; y*=a
            u,v=a*u-b*v,b*u+a*v
            assert y==a**n*x and y*y+out==x*x and u*u+v*v==x*x
            if n==2: assert u-y==-b*b*x
            ledger_count+=1

limits=[]
for p in (10,30,100,300,1000,10000):
    l=Q(p-1,p**3); a=1-8*l*(1-l)
    assert 1-a==8*l*(1-l)
    n=p*p
    amp=math.exp(n*math.log1p(-float(1-a)))
    energy=math.exp(2*n*math.log1p(-float(1-a)))
    limits.append(dict(p=p,amplitude=amp,energy=energy))
print(json.dumps(dict(subset_cases=subset_count,balanced_vectors=balanced_count,
    deficit_cases=deficit_count,fresh_record_steps=ledger_count,
    limit_diagnostics=limits,status="PASS"),indent=2))
