"""Finite exact scalar controls for MIX.md. No simulation of the full word."""
from fractions import Fraction as F


def mult(a, b):
    return tuple(tuple(sum(u*v for u,v in zip(row, col)) for col in zip(*b)) for row in a)


def check(q):
    rho = F(q-1, q)
    rhop = F(q, q+1)
    mu = F(1, q*q)
    cross = -rho*rhop/q / (1-F(1,q+1))
    assert cross == -rho/q
    fresh = -rhop * cross
    assert fresh == rho/(q+1)
    overlap_sq = fresh*fresh / (mu*(1-mu))
    assert overlap_sq == F(q*q*(q-1), (q+1)**3)
    assert 0 < 1-overlap_sq <= F(4,q)
    assert 1-sum(rho*F(1,q)**j for j in range(4)) == F(1,q**4)
    for beta in [2*rho/q, -2*rho*rho/q]:
        sb = ((-1,-2*beta), (0,1))
        sf = ((1,0), (-2*beta,-1))
        g = mult(sf,sb)
        g2 = mult(g,g)
        change = ((-1,0),(beta,1))
        c = 1-8*beta**2+8*beta**4
        s = 4*beta*(1-2*beta**2)
        assert mult(g2,change) == mult(change,((c,-s),(s*(1-beta**2),c)))
        assert c*c+s*s*(1-beta**2)==1
        back = mult(sb,sf)
        assert mult(g2,mult(back,back)) == ((1,0),(0,1))


if __name__ == '__main__':
    for q in range(2,259):
        check(q)
    print("257 exact fresh-edge overlaps and tails, 514 signed rotation and reverse cases")
