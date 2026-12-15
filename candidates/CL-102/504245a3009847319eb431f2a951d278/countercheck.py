from random import Random
from fractions import Fraction as Q

r=Random(102)
def fixture(p):
    a=[Q(r.randrange(-38,39),r.randrange(1,12)) for _ in range(p-1)]
    return a+[-sum(a)]
def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))
def pair(a,b):
    return Q(len(a)-1,len(a))*dot(a,b)

n=0
for p in range(2,27):
    for _ in range(20):
        A=fixture(p)
        for j,d in enumerate(A):
            v=[Q(1) if i==j else -Q(1,p-1) for i in range(p)]
            D=[a-d*b for a,b in zip(A,v,strict=True)]
            assert sum(D)==D[j]==pair(D,v)==0
            assert pair(A,A)==pair(D,D)+d*d
            assert [a+d*b for a,b in zip(D,v,strict=True)]==A
            if p==2: assert not any(D)
            n+=1
        if p>=3:
            X,Y=fixture(p-1),fixture(p-1)
            XX,YY=X+[0],Y+[0]
            assert pair(XX,YY)==Q((p-1)**2,p*(p-2))*pair(X,Y)
            n+=1
print(f'{n} exact balanced-removal, energy and adjacent-arity controls.')
