from fractions import Fraction as Q
import itertools

t = {Q(a,b) for a,b in itertools.product(range(-15,16),range(1,16))}
pairs = {(Q(-1),Q(0))}
for x in t:
    pairs.add(((1-x*x)/(1+x*x), 2*x/(1+x*x)))
for a,b in pairs:
    assert a*a+b*b == 1
    assert 1-((1+a)**2+b*b)/4 == (1-a)/2
    assert ((1-a)/2 > 0) == ((a,b) != (1,0))
    assert 1-(a*a+b*b) == 0
print(f"{len(pairs)} exact rational phases: fixed-reference contrast and equal-phase control passed")
