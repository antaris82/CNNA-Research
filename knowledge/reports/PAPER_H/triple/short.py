"""Exact controls for an off-chain probe in NO_SHORT.md."""
from fractions import Fraction as F
from random import Random

if not __debug__:
    raise RuntimeError("Enable assertions")


def add(x,a,y):
    return [s+a*t for s,t in zip(x,y)]


def tests(q,r,rng):
    # Plain coordinates in the Y_s basis for q <= s <= p+1.
    rho=[1-F(1,q+i) for i in range(r+2)]
    p=q+r
    Y=[[F(i==j) for j in range(r+2)] for i in range(r+2)]

    def dot(x,y):
        return sum(a*b*rho[min(i,j)] for i,a in enumerate(x)
                   for j,b in enumerate(y) if a and b)

    def cut(x,k):
        # Projection on the sector of width q+k, by conservation.
        z=x[:k+1]+[F() for _ in x[k+1:]]
        z[k]+=sum(x[k+1:])
        return z

    def turn(x,j):
        if j>r:
            return x
        if j<r:
            child=cut(x,j+1)
        else:
            # Remove the uniform continuation in each child branch.
            child=add(x,-dot(x,Y[-1])/rho[-1],Y[-1])
        a=add([-t for t in x],2,child)
        return add([-t for t in a],2,cut(a,j))

    z=add(Y[-1],-1,Y[-2])
    c=1-F(2,p*p)
    tests=0
    for j in range(3):
        if j!=r:
            assert turn(Y[0],j)==Y[0] and turn(z,j)==z
        for g in Y:
            w=turn(g,j)
            assert dot(w,w)==dot(g,g)
            assert w[-1]==(2*dot(g,Y[-2])/rho[-1]-c*g[-1] if j==r else g[-1])
            tests+=1
    gap=add(turn(Y[0],r),1,Y[0])
    assert dot(gap,gap)<=F(64,q*q)*rho[0]

    eta=F(1,128)
    x=Y[0]
    hits=0
    checks=0
    for _ in range(q//64):
        for j in [rng.choice([k for k in range(3) if k!=r]) for _ in range(3)]+[r]:
            x=turn(x,j)
            if j==r:
                hits+=1
        if hits>=eta*q:
            assert x[-1]**2*(rho[-1]-rho[-2])>=rho[0]*(eta/4)**2
            checks+=1
    assert checks
    return tests,checks


if __name__=="__main__":
    rng=Random(259)
    totals=[tests(q,r,rng) for q in (128,256,512,1024,2048) for r in range(3)]
    print("PASS",sum(a for a,b in totals),"rational probe columns and",
          sum(b for a,b in totals),"forced leakage samples")
