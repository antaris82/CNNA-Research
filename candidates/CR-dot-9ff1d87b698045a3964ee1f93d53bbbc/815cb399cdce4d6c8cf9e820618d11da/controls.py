from fractions import Fraction as F
from math import isqrt

for q in range(2, 4098):
    lam=F(q-1,q**3)
    extra=F(q-1,q*(q+1))
    target_sq=extra**2/(lam*(1-lam))
    ratio=F(q*(q-1),(q+1)**2)
    assert target_sq*(1-lam)==ratio
    assert target_sq>=ratio>=F(2,9)
    per_step_sq=F(8,q+1)
    needed=target_sq/per_step_sq
    k=isqrt(needed.numerator//needed.denominator)
    if k*k<needed:
        k+=1
    assert (k-1)**2*per_step_sq<target_sq<=k*k*per_step_sq
    assert 36*k*k>=q+1
    # Rank-one two-dimensional check for the largest local width at fixed label.
    # This is not a construction of an Omega word.
    tau=F(q,q+1)**2
    assert 0<4*tau*(1-tau)<=per_step_sq
    # In this low-budget regime the word can account for at most half the
    # uniform target amplitude; the squared norm error is at least 1/18.
    j=isqrt((q+1)//144)
    assert j*j*per_step_sq<=F(1,18)
print("4096 exact rational controls: target floor, wide count bound, and bounded-budget approximation.")
