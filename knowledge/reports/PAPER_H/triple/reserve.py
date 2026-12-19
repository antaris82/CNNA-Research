"""Finite energy and rank checks for RESERVE.md, using rational arithmetic."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def add(a,b):
    return tuple(x+y for x,y in zip(a,b,strict=True))


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b,strict=True))


def dot(a,b):
    weights=(1,F(1,2),F(1,4),1,1,1)
    assert len(a)==len(b)<=len(weights)
    return sum(x*y*z for x,y,z in zip(a,b,weights))


def energy(a):
    return dot(a,a)


def rank(rows):
    a=[list(map(F,row)) for row in rows]
    n=0
    for j in range(len(a[0])):
        k=next((k for k in range(n,len(a)) if a[k][j]),None)
        if k is None:
            continue
        a[k],a[n]=a[n],a[k]
        for k in range(n+1,len(a)):
            q=a[k][j]/a[n][j]
            a[k]=[x-q*y for x,y in zip(a[k],a[n],strict=True)]
        n+=1
    return n


def lift(a,b):
    h=F(1,2)
    hidden=[(1,0,h),(0,1,-h),(-1,0,h),(0,1,h)]
    visible=[(1,a,b),(1,a,-b),(1,a,b),(1,-a,b)]
    y=[x+w for x,w in zip(visible,hidden,strict=True)]
    assert all(sum(x*x for x in w)==F(5,4) for w in hidden)
    assert all(energy(w)==F(7,4) for w in visible)
    assert rank(y)==4 and rank(hidden)==3 and rank(visible)==3
    for i,j in product(range(4),repeat=2):
        assert dot(y[i],y[j])==(3 if i==j else 1)
    c=sub(y[0],y[2])
    s=sub(y[1],y[3])
    p=sub(add(y[0],y[2]),add(y[1],y[3]))
    assert rank([c,s,p])==3
    assert dot(c,s)==dot(c,p)==dot(s,p)==0
    x=y*2
    for j in range(4):
        z=add(add(x[j],x[j+2]),sub(x[j+1],x[j+3]))
        w=sub(add(x[j],x[j+2]),sub(x[j+1],x[j+3]))
        assert energy(z)+energy(w)==24
        if not j:
            assert energy(z[:3])==12 and energy(w[:3])==8
    return y


if __name__=="__main__":
    for a,b in product([-1,1],repeat=2):
        lift(a,b)
    print("PASS 4 polarities, 64 lifted Gram entries, 16 signed ledgers, exact ranks")
