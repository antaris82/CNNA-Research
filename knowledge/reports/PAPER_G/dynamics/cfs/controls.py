"""Exact finite controls for Paper G, independently of Lean. Python 3, stdlib."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Basis (u, Qu-lambda*u), Gram diag(1, g). No square roots or floats.
# P=diag(1,0), Q=((lambda,g),(1,1-lambda)).
def invariants(lam, x, y, v, w):
    # [(x-y)P+yI] [(v-w)Q+wI], eigenvalues x,y and v,w per factor.
    g = lam*(1-lam)
    a, b = x*(w+(v-w)*lam), x*(v-w)*g
    c, d = y*(v-w), y*(w+(v-w)*(1-lam))
    tr, det = a+d, a*d-b*c
    return tr, det, tr**2-4*det

def kernel(lam, t, s):
    tr, det, D = invariants(lam, (1+t)/2, (1-t)/2, (1+s)/2, (1-s)/2)
    assert det >= 0 and D == (t-s)**2/4 + lam*t*s*(1-(1-lam)*t*s)
    # Squared spectral weight: same weak sign or a conjugate pair.
    return D, max(D, F(0))/2, tr**2 if D >= 0 else 4*det

arities = range(2, 130)
overlaps = [F(p-1, p**3) for p in arities]
for lam in overlaps:
    for h in (lam, lam**2, F(1)):
        tr, det, D = invariants(lam, F(2), -2*h, F(2), -2*h)
        W = (1+h)**2*lam
        assert (tr, det, D) == (4*(W-2*h), 16*h**2, 16*W*(W-4*h))
        assert D > 0 if h == lam**2 else D < 0
        if h < 1:
            t = (1+h)/(1-h)
            assert kernel(lam, t, t)[0] == D/(2*(1-h))**4
            if lam == F(1, 8):
                print(f"p=2 h={h} tau={t} raw D={D} normalized D={kernel(lam,t,t)[0]}")
print(f"p=2..129: {3*len(arities)} raw signed products, {2*len(arities)} normalized products passed")

radii = tuple(map(F, ("1", "10001/10000", "21/20", "6/5", "5/4", "3/2", "2", "4", "101")))
masses = [F(k, 8) for k in range(9)] + [F(499,1000), F(501,1000)]
n = hits = 0
for lam in overlaps + [F(9,25), F(499,1000)]:
    S0 = (1+lam**2)/4
    for t, s in product(radii, repeat=2):
        D, L, K = kernel(lam, t, s)
        delta = t*t+s*s-2
        assert 2*L >= lam**2-lam*(1-lam)*delta/2
        for a in masses:
            b = 1-a
            S = (a*a*t*t+b*b*s*s)/2 + 2*a*b*L
            T = (a*(1+t*t)/2)**2 + (b*(1+s*s)/2)**2 + 2*a*b*K
            assert T == 2*S+(a*t*t+b*s*s-1)**2/4
            assert S >= S0 and T >= 2*S0
            assert (S == S0) == (a == F(1,2) and t == s == 1) == (T == 2*S0)
            n += 1
            hits += S == S0
print(f"{n} action and boundedness cases passed, {hits} unique grid minima across {len(overlaps)+2} overlaps")
assert kernel(F(1,8), F(21,20), F(21,20))[0] == F(49833,10240000)
assert kernel(F(1,8), F(6,5), F(6,5))[0] == -F(117,2500)
assert kernel(F(9,25), F(5,4), F(5,4)) == (0, 0, F(81,1024))
print("Dot binary witnesses and exact repeated-root case (lambda=9/25, tau=5/4) passed")
for m, lam, target in [(2,F(1,8),F(65,256)), (2,F(0),F(1,4)), (3,F(1,4),F(3,16))]:
    _, L, K = kernel(lam, F(1), F(1))
    S, T = (F(1,2)+(m-1)*L)/m, (1+(m-1)*K)/m
    assert (S,T) == (target,2*target)
    print(f"Rank one, m={m}, lambda={lam} S={S} T={T}")
print("PASS (finite checks only)")
