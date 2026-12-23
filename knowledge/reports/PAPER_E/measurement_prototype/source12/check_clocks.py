"""Finite clock, phase and perturbation controls. No data are simulated as observations."""
from fractions import Fraction as Q
from math import floor
from pathlib import Path
from sys import path
path.insert(0,str(Path(__file__).resolve().parent))
from check_pilot import positives

if not __debug__:
    raise RuntimeError("Run without -O")

# Same enclosure as the angle certificate, independently decoded by check_review11.
scale, pl = 2**50, 259017164862312
lo, hi = Q(pl,scale), Q(pl+1,scale)
assert Q(1,5)<lo<hi<Q(1,4)
for lag, span in [(1,4),(100,434),(752,3268)]:
    assert span < lag/hi < lag/lo < span+1
    print(f"lag {lag} in source order: raw spans {span} or {span+1} by angle interval")
# Match the integer crossing formula to the direct recurrence. Index zero is silent.
first=list(positives(3300))
assert all(t == floor(j/hi) == floor(j/lo) for j,(t,_,_) in enumerate(first,1))
assert len(first) == floor(3300*lo) == floor(3300*hi)
# Check gain and sign margins separately. Additive error is on the signed bias.
# Include the exactly zero startup product in the test for false light.
for n in (435,3269):
    u,v = 0,1
    low, high = 1,-1
    for t in range(n):
        signal = Q(7*u*v,2**(2*t+3))
        if signal > 0:
            low = min(low, signal)
        elif t:
            high = max(high, signal)
        u,v=v,-3*v-4*u
    assert high < 0
    K = 1+floor(1/low)
    radius = min(low-Q(1,K),-high)
    assert radius>0 and 0 < K*radius/2 < 1
    assert K*(low-radius) >= 1 and high+radius<=0
    print(f"{n} raw slots, K={K}, symmetric bias tolerance excluding t=0 {float(radius):.10g}, including t=0 zero")
# Monitor of the early transport row.
P = Q(3033,1024)
e,l = P*Q(81,337),P*Q(256,337)
assert (e,l)==(Q(729,1024),Q(9,4))
for diff in (0,Q(1,10),Q(35,100),Q(3559,10000)):
    m=(e-2*diff)*(l-e-2*diff)
    assert m>0
    K = 1 + floor(1/m)
    for base in (0,e,l):
        for j in range(-50,51):
            y=base+diff*Q(j,50)
            val=K*(2*y-e)*(P-2*y)
            assert val>=1 if base==e else val<=0
assert e/2 == e-e/2
print("Monitor at error e/2: silence and early can coincide, so the strict bound matters.")
for count in (17145000,18345000):
    interval=Q(1800*10**9,count)
    upper = Q(5*count,1800*10**9)
    assert interval>98000 and upper<Q(51,10**6)
    print(f"Table I: {count} in 1800 s, reciprocal rate {float(interval/1000):.6f} us, conservative retained fraction at 1 ns {float(upper):.8f}")
print("PASS")
