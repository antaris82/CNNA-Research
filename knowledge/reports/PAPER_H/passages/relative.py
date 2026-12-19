"""All-step relative loss test. Exact checks and a separate floating-point study."""
from math import asin, cos, sin, sqrt
from fractions import Fraction as F
from grid import N, coefficients, dot, turn, unit


def fixed(q, c, last):
    r = F(1)
    point = unit(0,0)
    count = 0
    hits = []
    for p in range(q,last):
        rho = F(p-1,p)
        threshold = 1-rho*rho if c==2 else 4*rho**3/p
        B = F(2,p+1)
        epsilon = 2*asin(1/p)
        for t in range(1,200*p+3):
            A,C,d = coefficients(p,p+1,t)
            new = 1+A*(C-1)+d*(r-1)
            count += 1
            if p<N:
                point = turn(0,p,p+1)(point)
                assert dot(point,point)==1 and new==dot(unit(0,0),point)
            check = float(B)+(-1)**t*(float(r-B)*cos(t*epsilon)
                                    +float(1-r)*sin(t*epsilon)/sqrt(p*p-1))
            assert abs(float(new)-check)<1e-12
            if new*new <= (1-threshold)*r*r:
                r = new
                hits.append(t)
                break
        else:
            raise ArithmeticError(("test bound",q,c,p))
    return count, hits, r


def run(q,c):
    r = 1.
    first = []
    for p in range(q,2*q):
        rho = 1-1/p
        T = 1-rho*rho if c==2 else 4*rho**3/p
        B, epsilon = 2/(p+1), 2*asin(1/p)
        h = (1-r)/sqrt(p*p-1)
        for t in range(1,200*p+3):
            new = B+(-1)**t*((r-B)*cos(t*epsilon)+h*sin(t*epsilon))
            if new*new <= (1-T)*r*r:
                first.append(t)
                r = new
                break
        else:
            raise ArithmeticError((q,c,p))
    return first,r


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    exact = 0
    for q in (2,3,4,8,16,32,64,96):
        for c in (2,4):
            n, hits, r = fixed(q,c,2*q)
            exact += n
            if q==3: assert hits==[1,5,7]
            if q==2 and c==2: assert hits==[1,16]
            if q>=8:
                h,v = run(q,c)
                assert h==hits and abs(v-float(r))<1e-11
    print(exact,"exact signed returns checked, including all odd candidates")
    print("q c initial other-odd-count terminal-energy predicted-limit")
    for q in (16,64,256,1024,4096,16384):
        for c in (2,4):
            t,z=run(q,c)
            print(q,c,t[0],sum(k%2 for k in t[1:]),f"{z*z:.9f}",2.**(-c))
            if q>=256:
                assert t[0]==1 and all(k%2==0 for k in t[1:]) and z<0
                assert abs(z*z-2.**(-c))<5/sqrt(q)
