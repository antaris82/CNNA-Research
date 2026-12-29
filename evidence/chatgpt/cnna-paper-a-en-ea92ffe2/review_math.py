from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from collections import Counter

def tau(n):
    return F(n,n-1)
def theta(q,r,k):
    return F((r-q)*(q**(2*k)-1),(q+1)*(r-1)*q**(2*k))
seen={}
collisions=Counter()
orders=[]
tests=0
for q,r in combinations(range(2,62),2):
    key=theta(q,r,1),theta(q,r,2)
    assert key not in seen
    seen[key]=(q,r)
    collisions[key[0]]+=1
    assert (key[1]/key[0]-1)*q*q==1
    assert 1-key[0]*q*q/(q-1)==F(q-1,r-1)
    prefactor=F(q-1,q+1)*(tau(q)-tau(r))
    assert prefactor==F(r-q,(q+1)*(r-1))
    s=F(0)
    for k in range(1,11):
        s+=F(1,q**(2*k-2))+F(1,q**(2*k-1))
        value=theta(q,r,k)
        assert value==prefactor*s/tau(q)
        assert 0<value<F(1,q+1)
        if (4*value-2).denominator==1:orders.append((q,r,k))
        tests+=1
assert orders==[(2,6,2)]
assert theta(2,3,1)==F(1,8) and theta(2,3,2)==F(5,32)
print(len(seen),'distinct width pairs,',sum(x>1 for x in collisions.values()),'colliding one-step values')
print(tests,'rational D1 tests. Only integral trace in tested range',orders)
print('Test range 2 <= q < r <= 61, 1 <= k <= 10.')
# W has basis d_j=e_j-e_center; the Euclidean Gram entries are 1+delta_ij.
# Q d_j = u = sum(d_j)/4, P d_j = d_j-u = a_j.
# <u,d_j>=5/4, <a_i,d_j>=delta_ij-1/4.
I=range(4)
indices=list(combinations_with_replacement(I,2))
def delta(i,j):return F(int(i==j))
def rank(M):
    M=[list(row) for row in M]
    n=0
    for j in range(len(M[0])):
        pivot=next((k for k in range(n,len(M)) if M[k][j]),None)
        if pivot is None:continue
        M[n],M[pivot]=M[pivot],M[n]
        M[n]=[a/M[n][j] for a in M[n]]
        for k in range(n+1,len(M)):
            x=M[k][j]
            if x:
                M[k]=[a-x*b for a,b in zip(M[k],M[n],strict=True)]
        n+=1
    return n
def constraints(sign):
    result=[]
    for i in I:
        def K(a,j):
            return (delta(a,i)-F(1,4))*F(5,4)+sign*F(1,4)*(delta(i,j)-F(1,4))
        for x,y in indices:
            row=[]
            for a,b in indices:
                def G(l,m):return int((min(l,m),max(l,m))==(a,b))
                row.append(sum(K(t,x)*G(t,y)+G(x,t)*K(t,y) for t in I))
            result.append(row)
    return result
for sign in [1,-1]:
    C=constraints(sign)
    lor=[F(3,2)-delta(i,j) for i,j in indices]
    eu=[1+delta(i,j) for i,j in indices]
    def in_nullspace(v):
        return all(not sum(a*b for a,b in zip(row,v,strict=True)) for row in C)
    assert rank(C)==9 and in_nullspace(lor)==(sign==1) and in_nullspace(eu)==(sign==-1)
    print('K = B', '+' if sign==1 else '-', 'B^T. 40 by 10 rational system, rank',rank(C), 'nullity 1. Q-P:',in_nullspace(lor),' Q+P:',in_nullspace(eu))
