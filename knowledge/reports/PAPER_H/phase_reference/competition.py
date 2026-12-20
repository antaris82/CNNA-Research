"""Independent finite controls for COMPETITION.md. The infinite claims are analytic."""
from fractions import Fraction as F
from math import sin, cos, pi, sqrt, fsum
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def check_planes():
    # c = actual-type polar overlap values and additional rational controls.
    for c in [F(1,4), F(3,5), F(4,5), F(8,9), F(99,101)]:
        s2=1-c*c
        # Work in the nonorthogonal unit basis e,b with <e,b>=c.
        def ip(v,w):
            return v[0]*w[0]+v[1]*w[1]+c*(v[0]*w[1]+v[1]*w[0])
        def p(x):
            return [ip([1,0],x),0]
        def q(x):
            return [0,ip([0,1],x)]
        v=[1,1]
        assert ip(v,v)==2+2*c
        assert p(v)==[1+c,0] and q(v)==[0,1+c]
        for x in product(range(-6,7),repeat=2):
            assert p(q(p(x)))==[c*c*p(x)[0],0]
            assert min(ip(p(x),p(x)),ip(q(x),q(x)))<=(1+c)*ip(x,x)/2
            # Deficit inequality from the top eigenvalue.
            total=ip(p(x),p(x))+ip(q(x),q(x))
            assert (1+c)*ip(x,x)-total>=c*(ip(x,x)-ip(v,x)**2/(2+2*c))
        assert s2>0
    print("845 rational two-plane controls across five overlaps")


def check_sine():
    # Exact sine diagonalization of a finite even unilateral path.
    # This is a finite comparison, not a closed Omega sector.
    for n in (16,32,64):
        t=[pi*(k+1)/(n+1) for k in range(n)]
        v=[[sqrt(2/(n+1))*sin((i+1)*u) for u in t] for i in range(n)]
        polar=[[fsum(v[i][k]*v[j][k]*(1 if cos(t[k])>0 else -1)
                     for k in range(n)) for j in range(n)] for i in range(n)]
        assert all(abs(polar[i][j])<1e-13 for i in range(n)
                   for j in range(n) if (i+j)%2==0)
        M=[[polar[i][j]**2 for j in range(0,n,2)] for i in range(1,n,2)]
        assert max(abs(sum(row)-1) for row in M)<1e-12
        assert max(abs(sum(col)-1) for col in zip(*M))<1e-12
        T=[[dot(x,y) for y in zip(*M)] for x in zip(*M)]
        assert max(abs(sum(row)-1) for row in T)<1e-12
        assert min(T[i][i+1] for i in range(n//2-1))>0.
        assert all(abs(T[i][j]-T[j][i])<1e-12 for i in range(n//2) for j in range(n//2))
        # Near the endpoint the finite sine sign approaches the infinite entry.
        assert abs(polar[1][0]-8/(3*pi))<.018
        print(n,"finite even path: two bases, stochastic pair product, polar entry",
              format(polar[1][0],".8f"))


def check_mixture():
    # Exact two-basis coordinate model: each row pair is an orthogonal basis.
    u=(F(1),F(0));v=(F(0),F(1));a=(F(3,5),F(4,5));b=(F(-4,5),F(3,5))
    for eta in [F(0), F(1,8), F(1,2), F(7,8), F(1)]:
        for x in product(range(-2,3),repeat=2):
            strength=eta*(dot(u,x)**2+dot(v,x)**2)+(1-eta)*(dot(a,x)**2+dot(b,x)**2)
            assert strength==dot(x,x)
    print("125 rational mixed-resolution normalizations")


if __name__=="__main__":
    check_planes()
    check_sine()
    check_mixture()
