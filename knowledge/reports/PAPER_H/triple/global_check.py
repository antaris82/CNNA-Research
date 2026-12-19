"""Finite controls for GLOBAL_TIME and LOCALITY. These do not simulate infinite sweeps."""
from fractions import Fraction as F
from math import sqrt, sin, cos, dist

if not __debug__:
    raise RuntimeError("Enable assertions")


def weight2(j):
    if j<2:
        return F(1,8)
    return F(2*j*j-1,j*j*(j+1)**2)


def skew(x,a,b):
    return (-a*x[1],a*x[0]-b*x[2],b*x[1])


def dual(x,t,a,b):
    u=skew(x,a,b)
    v=skew(u,a,b)
    r=sqrt(a*a+b*b)
    return [xi+sin(t*r)/r*ui+(1-cos(t*r))/(r*r)*vi for xi,ui,vi in zip(x,u,v)]


def sweep(x,t,a,b,reverse):
    z=list(x)
    for i in ((1,0) if reverse else (0,1)):
        angle=t*(a,b)[i]
        c,s=cos(angle),sin(angle)
        u,v=z[i:i+2]
        z[i:i+2]=c*u-s*v,s*u+c*v
    return z


def check():
    acc=F(0)
    total=0.
    for i in range(4096):
        w=weight2(i)
        assert 0<w<=F(7,36)
        acc+=w
        total+=sqrt(w)
        q=i+1
        if q>=2:
            rho=F(i,q)
            assert acc==rho**2
            assert total/q<=2/sqrt(27)+1e-14
            # Root-row block rho*(I - 11^T/q) of the harmonic projection.
            seen=float(rho)*(float(acc)-total**2/q)
            assert -1e-13<=seen<=1
    assert seen>0.95 and weight2(2)==F(7,36)
    print("4096 exact weights, visible energy on S e at q=4096",round(seen,7))
    for n in range(2,513):
        d=[0]*(n+1)
        for i in range(n):
            d[i+1]+=1
            if i:
                d[i-1]-=1
        assert sum(u*u for u in d)==3
    print("511 endpoint counts")
    for a,b in [(sqrt(weight2(i)),sqrt(weight2(j))) for i,j in [(0,2),(2,6),(4,1)]]:
        for x in [(1,0,0),(0,1,0),(0,0,1)]:
            for n in (1,4,16,64,256):
                t=1/n
                target=dual(x,1,a,b)
                for reverse in (True,False):
                    z=x
                    for _ in range(n):
                        z=sweep(z,t,a,b,reverse)
                    assert dist(z,target)<=t
        assert dist(sweep([1,0,0],1,a,b,False),sweep([1,0,0],1,a,b,True))>1.e-6
    print("90 floating two-plane sweep comparisons in both orders")


if __name__=="__main__":
    check()
