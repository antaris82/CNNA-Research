from fractions import Fraction as Q
from itertools import product
from math import prod

def basis(n,i):
    return tuple(Q(j==i) for j in range(n))

def add(a,b):
    return tuple(x+y for x,y in zip(a,b,strict=True))

def scl(k,x):
    return tuple(k*a for a in x)

def sub(a,b):
    return add(a,scl(-1,b))

def dot(a,b):
    return sum((x*y for x,y in zip(a,b,strict=True)),Q(0))

def cols_matrix(cols):
    return tuple(zip(*cols,strict=True))

def mm(A,B):
    return tuple(tuple(dot(a,b) for b in zip(*B,strict=True)) for a in A)

def det(A):
    z=[list(row) for row in A]
    d=Q(1)
    for i in range(len(z)):
        j=next((j for j in range(i,len(z)) if z[j][i]),None)
        if j is None:
            return Q(0)
        if i!=j:
            z[i],z[j]=z[j],z[i]
            d=-d
        d*=z[i][i]
        for j in range(i+1,len(z)):
            a=z[j][i]/z[i][i]
            z[j]=list(sub(z[j],scl(a,z[i])))
    return d

checks=0
for p in range(2,13):
    E=[basis(p,i) for i in range(p)]
    W=[sub(E[i],E[-1]) for i in range(p-1)]
    unit=[sub(e,(Q(1,p),)*p) for e in E]
    def pair(x,y): return Q(p,p-1)*dot(x,y)
    def P(i,x): return scl(pair(unit[i],x),unit[i])
    def M(i,x): return sub(scl(2,P(i,x)),x)
    for i,j in product(range(p),repeat=2):
        assert pair(unit[i],unit[j])==(Q(1) if i==j else -Q(1,p-1))
        checks+=1
        for x in W:
            expected=scl(pair(unit[i],unit[j]),sub(scl(pair(unit[j],x),unit[i]),scl(pair(unit[i],x),unit[j])))
            assert sub(P(i,P(j,x)),P(j,P(i,x)))==expected
            checks+=1
    gram=tuple(tuple(pair(i,j) for j in unit[:-1]) for i in unit[:-1])
    assert det(gram)==(Q(p,p-1)**(p-2))/Q(p-1)
    checks+=1
    identity=tuple(basis(p-1,i) for i in range(p-1))
    mirrors=[cols_matrix([M(i,v)[:-1] for v in W]) for i in range(p)]
    for A in mirrors:
        assert mm(A,A)==identity
        assert det(A)==(-1)**(p-2)
        checks+=2
    if p<=3:
        found={identity}
        stack=[identity]
        while stack:
            A=stack.pop()
            for M0 in mirrors:
                B=mm(A,M0)
                if B not in found:
                    found.add(B)
                    stack.append(B)
                assert len(found)<=6
        assert len(found)==(1 if p==2 else 6)
        checks+=1

for i,j,k in product(range(7),repeat=3):
    if len({i,j,k})!=3:
        continue
    s=next(x for x in range(7) if x not in (i,j,k))
    signs=tuple(-1 if x in (i,s) else 1 for x in range(7))
    assert prod(signs)==1 and signs[i]*signs[j]*signs[k]==-1
    checks+=2
print(f'{checks} exact rational Gram, determinant, commutator, finite group and triple-sign checks.')
