"""Finite exact checks of first block hits on the evolving single-site return."""
from fractions import Fraction as F
from grid import N, coefficients, dot, turn, unit


def test(q,c):
    p = q
    r = F(1)
    cost = F(0)
    full = unit(0,0)
    checks = 0
    while True:
        rho = F(p-1,p)
        T = 1-rho*rho if c==2 else 4*rho**3/p
        if r*r < T:
            return p,checks
        B = F(2,p+1)
        d = 2 - F(16*(p*p-1),p**4)
        z = r-B
        zn = z*d/2+(1-r)*F(4*(p*p-2),p**4)
        for n in range(1,2*p+1):
            z,zn = zn,d*zn-z
            y = B+z
            if p<N:
                op = turn(0,p,p+1)
                full = op(op(full))
                assert dot(full,full)==1 and dot(unit(0,0),full)==y
            if n<=4 or r*r-y*y>=T:
                A,C,V = coefficients(p,p+1,2*n)
                assert 1+A*(C-1)+V*(r-1)==y
            checks += 1
            if r*r-y*y >= T:
                cost += T
                assert y*y + cost <= 1
                r = y
                break
        else:
            raise ArithmeticError("No crossing witnessed within test range")
        p += 1


if __name__=="__main__":
    total = 0
    runs = 0
    for q in (2,3,4,8,16,24,32,48,64,96):
        for c in (2,4):
            stop,n = test(q,c)
            print("q",q,"c",c,"stop",stop)
            total += n
            runs += 1
    print(f"PASS {runs} runs, {total} exact comparisons and {runs} depletion certificates")
