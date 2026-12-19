"""Exact controls using orthogonal projections in rational plane coordinates."""
from fractions import Fraction as F

def product(A, B):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*B)) for row in A)

def step(mu):
    # Metric diag(mu,1-mu). D reads the first coordinate.
    # E projects onto (1,1) of unit norm in this metric.
    D = ((1,0),(0,0))
    E = ((mu,1-mu),(mu,1-mu))
    I = ((1,0),(0,1))
    G = ((mu,0),(0,1-mu))
    assert product(E,E) == E
    assert product(tuple(zip(*E)),G) == product(G,E)
    def reflect(P):
        return tuple(tuple(2*p-i for p,i in zip(r,s)) for r,s in zip(P,I))
    W = product(reflect(D),reflect(E))
    assert product(product(tuple(zip(*W)),G),W) == G
    return I, W

def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stars = pairs = 0
    exceptional = set()
    for q in range(2,22):
        for m in range(q+1,36):
            mu = F(m-q,q*(m-1))
            R,W = step(mu)
            for r in range(1,37):
                R = product(W,R)
                closed = R[0][1] == 0
                expected = (q,m) in ((2,3),(3,9)) and r % 3 == 0
                assert closed == expected, (q,m,r)
                if closed:
                    exceptional.add((q,m))
                stars += 1
        lam = F(q-1,q**3)
        R,W = step(lam)
        # Input v=(1,0) rescaled to unit norm. Energies share the same denominator.
        x = ((W[0][0],),(-W[1][0],))
        y = ((W[0][0],),( W[1][0],))
        assert x[0] == y[0] and x[0][0] != 0
        assert lam*x[0][0]**2+(1-lam)*x[1][0]**2 == lam
        for r in range(1,65):
            R = product(W,R)
            assert product(R,x)[0][0]**2 != product(R,y)[0][0]**2
            pairs += 1
    assert exceptional == {(2,3),(3,9)}
    print(stars, "single-plane star samples,", pairs, "equal-energy adjacent samples")
    print("closures", sorted(exceptional), "only at multiples of three")
if __name__ == "__main__":
    main()
