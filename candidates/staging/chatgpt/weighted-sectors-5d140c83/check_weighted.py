"""Finite diagnostics for the separate analytical note on weighted sectors.
Python 3.11+ and SymPy. The finite models have free outlets at their leaves.
"""
import itertools as it
from functools import lru_cache
import random
import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions")

def paths(v, width, n):
    return [v+s for s in it.product(range(width), repeat=n)]

def finite(q, r, v, d, seed):
    # A vertex word other than () also identifies the incoming edge.
    k = len(v)
    p_leaves = paths((), q, d+k)
    s_leaves = paths(v, r, d)
    edges = sorted({w[:h] for w in p_leaves+s_leaves for h in range(1,len(w)+1)})
    rng = random.Random(seed)
    rho = {e:sp.Rational(10, rng.randrange(10,21) if seed else 10) for e in edges}
    W = sp.diag(*(rho[e] for e in edges))
    def projector(start, leaves):
        # Zero-sum boundary basis, each column is a signed pair of unit paths.
        X = sp.Matrix([[int(len(start)<len(e) and w[:len(e)]==e) for w in leaves] for e in edges])
        B = X[:,1:]-X[:,0]*sp.ones(1,X.cols-1)
        return B*(B.T*W*B).inv()*B.T*W
    P, Q = projector((),p_leaves),projector(v,s_leaves)
    assert P*P==P and Q*Q==Q and P.T*W==W*P and Q.T*W==W*Q
    comm = P*Q-Q*P
    assert comm.rank(iszerofunc=lambda a: a==0) == 2
    measured = (P*Q).trace()-(q**d-1)
    assert 0<measured<1
    @lru_cache(None)
    def R(w,t):
        if len(w)==k+d:
            return sp.S.Zero
        return 1/sum(1/(rho[e]+R(e,t)) for e in paths(w,t,1))
    up = sp.oo
    for i in range(k):
        a,b = v[:i],v[:i+1]
        conductance = 1/up+sum(1/(rho[e]+R(e,q)) for e in paths(a,q,1) if e!=b)
        up = rho[b]+1/conductance
    predicted = (R(v,q)-R(v,r))/(up+R(v,q))
    assert measured==predicted

def infinite_unit():
    cases=0
    for q in range(2,20):
        x=sp.Rational(1,q-1)
        a=sp.oo
        for k in range(1,13):
            a=1+1/(1/a+sp.Rational((q-1)**2,q))
            for r in range(q+1,q+7):
                observed=(x-sp.Rational(1,r-1))/(a+x)
                target=sp.Rational(r-q,(q+1)*(r-1))*(1-sp.Rational(1,q**(2*k)))
                assert observed==target
                cases+=1
            if k==1:
                tilted=(x-sp.Rational(1,q))/(a-sp.Rational(1,2)+x)
                assert tilted==sp.Rational(2*(q-1),q*(q*q+2*q-1))
                if q==2:assert tilted==sp.Rational(1,7)
    print(cases,"unit identities, 18 single-edge perturbations")

if __name__=="__main__":
    infinite_unit()
    cases=0
    for q,r,v,d in [(2,3,(0,),1),(2,3,(1,),2),(2,4,(1,),2),(2,3,(0,1),2),
                    (2,3,(1,0,1),1),(3,4,(2,),1),(3,5,(1,2),1)]:
        for seed in [0,5,19,37]:
            finite(q,r,v,d,seed)
            cases+=1
    print(cases,"exact finite matrix tests")
