from fractions import Fraction as Q
from itertools import product
import json

def mv(a,x):
    return [sum(v*y for v,y in zip(row,x)) for row in a]

def mat(p,r):
    return [[Q(p*(i==j)-1,p**3) for j in range(r)] for i in range(r)]

cases=0
for p in range(2,10):
    for r in range(1,min(p,5)+1):
        M=mat(p,r)
        for x in product(range(-1,2),repeat=r):
            v=mv(M,x)
            assert all(p*(xj-p*p*y)==sum(x) for xj,y in zip(x,v))
            assert all(y==Q(xj,p*p) for xj,y in zip(x,v)) if sum(x)==0 else True
            # Compare iterated scaled compression with its spectral formula.
            mu=Q(sum(x),r); y=list(map(Q,x))
            for k in range(4):
                assert y==[Q(z)-mu+(1-Q(r,p))**k*mu for z in x]
                y=[p*p*z for z in mv(M,y)]
            cases+=1
        # Native coefficient Gram (up to scale); strict-subset positive definite,
        # full-list collective null; contrast remains unchanged under p^2 M.
        assert mv(M,[1]*r)==[Q(p-r,p**3)]*r
        for i in range(r-1):
            x=[0]*r;x[i]=1;x[-1]=-1
            assert mv(M,x)==[Q(z,p*p) for z in x]
        # Relative residual after rescaling equals all-ones matrix.
        R=[[p*(int(i==j)-p*p*M[i][j]) for j in range(r)] for i in range(r)]
        assert R==[[1]*r for _ in range(r)]
        assert mv(R,[1]*r)==[r]*r
# Block averaging example: one visible amplitude, both energy channels positive.
for a,b in product(range(1,8),repeat=2):
    rec=((a,b),(a,-b))
    assert [Q(sum(row[i] for row in rec),2) for i in range(2)]==[a,0]
    assert [Q(sum(row[i]**2 for row in rec),2) for i in range(2)]==[a*a,b*b]
# Noncommuting scale/time limit diagnostics (exact rationals).
examples=[]
for p in (10,30,100,300):
    r=3
    examples.append({'p':p,'collective_after_1':float(1-Q(r,p)), 'after_p':float((1-Q(r,p))**p),'after_p_squared':float((1-Q(r,p))**(p*p))})
print(json.dumps({'exact_vector_cases':cases,'iterations_per_case':4,'block_cases':49,'status':'PASS','examples':examples},indent=2))
