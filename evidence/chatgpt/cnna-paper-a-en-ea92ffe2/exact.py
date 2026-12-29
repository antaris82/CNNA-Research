from fractions import Fraction as Q
from math import prod
from itertools import combinations

def lam(q,r,k):
    assert 2<=q<r and k>=1
    return Q(r-q,(q+1)*(r-1))*(1-Q(1,q**(2*k)))

def haar(q,n):
    return sum(Q((q-1)*(q-1)*q**i, ((q-1)*q**i)**2) for i in range(n))

pairs={}
special=[]
angles=0
for q,r in combinations(range(2,42),2):
    a,b=lam(q,r,1),lam(q,r,2)
    assert a==Q(q-1,q)**2*(Q(1,q-1)-Q(1,r-1))
    assert b/a-1==Q(1,q*q)
    assert 1+Q(q-1,1)/(1-Q(q*q,q-1)*a)==r
    assert (a,b) not in pairs
    pairs[(a,b)]=(q,r)
    for k in range(1,9):
        x=lam(q,r,k)
        assert x==a*sum(Q(1,q**(2*j)) for j in range(k))
        assert x*(q+1)*(r-1)/(r-q)==(1-Q(1,q))*haar(q,2*k)
        assert 0<x<Q(1,q+1)
        if (4*x-2).denominator==1:special.append((q,r,k))
        angles+=1
assert special==[(2,6,2)]
assert pairs[(Q(1,6),Q(5,24))]==(2,4)
assert pairs[(Q(1,6),Q(5,27))]==(3,9)
assert Q(1,3)*haar(2,4)*haar(3,4)==Q(25,27)
print(len(pairs),"distinct ordered data pairs from widths 2..41,",angles,"angle/trace checks, integral trace:",special)
print("Same first value 1/6, second 5/24 or 5/27. For S={2,3}, k=2, product 25/27.")
cnt=0
for Y in range(2,11):
    for mask in range(1<<(Y-1)):
        selected=[q for q in range(2,Y+1) if mask>>(q-2)&1]
        for k in range(1,5):
            x=prod(lam(q,q+1,k)*(q+1)*q for q in selected)
            assert x==prod((1-Q(1,q))*haar(q,2*k) for q in selected)
            assert 0<=1-x<=Q(Y-1,Y*2**(2*k-2))
            cnt+=1
print(cnt,"selected products, including empty selections, verified.")
def density(eta,sigma,x):
    return (1-eta*eta)/(1+eta*eta-2*sigma*eta*x)
for eta in [Q(1,99),Q(1,3),Q(1,2),Q(98,99)]:
    for x in [-1,Q(-3,5),0,Q(3,5),1]:
        a,b=density(eta,1,x),density(eta,-1,x)
        assert (a==b)==(x==0)
        assert a==density(eta,-1,-x)
        assert a>0 and b>0
        if abs(x)==1: assert a*b==1
print("20 rational density comparisons verified.")
