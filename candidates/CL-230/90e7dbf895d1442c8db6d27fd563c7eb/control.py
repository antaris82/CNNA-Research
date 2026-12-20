from fractions import Fraction as Q
from itertools import product

qs = (Q(-2),Q(1,3),Q(0),Q(2,5))
masks = list(product((0,1), repeat=4))
weights = [Q(1),Q(3,2),Q(2),Q(5,3)]

def energy(x):
    return sum((c*a*a for c,a in zip(weights,x)),Q(0))

def flip(f,x):
    return tuple((-a if b else a) for a,b in zip(x,f))

checks = 0
for x in product(qs,repeat=4):
    for f in masks:
        fx = flip(f,x)
        assert energy(fx) == energy(x)
        assert flip(f,fx) == x
        checks += 2
        for g in masks:
            xor = tuple(a^b for a,b in zip(f,g))
            masked = tuple(a if bit else Q(0) for a,bit in zip(x,xor))
            gx = flip(g,x)
            difference = tuple(a-b for a,b in zip(fx,gx))
            assert energy(difference) == 4*energy(masked)
            assert flip(g,fx) == flip(xor,x)
            checks += 2
print(f'Finite rational sign-mask comparison: {checks} exact checks')

# An infinite geometric profile with energy sum 1. The energy of row j is
# 3/4 * 4^(-j), while a moving unit on that same row has energy 1.
for j in range(24):
    fixed_gap = 4*Q(3,4)*Q(1,4)**j
    assert fixed_gap == 3*Q(1,4)**j
    moving_gap = Q(4)
    assert moving_gap >= fixed_gap
print('24 geometric fixed-profile versus moving-unit controls')
