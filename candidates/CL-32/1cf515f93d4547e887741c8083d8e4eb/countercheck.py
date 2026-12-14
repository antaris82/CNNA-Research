from fractions import Fraction as Q
from itertools import product

def prefixes(w):
    return {w[:i] for i in range(1,len(w)+1)}

def dist(a,b):
    return len(prefixes(a) ^ prefixes(b))

def four(a,b,c,d):
    return (dist(a,b)+dist(c,d),dist(a,c)+dist(b,d),dist(a,d)+dist(b,c))

checks = 0
for q, depth in ((1,4),(2,3),(3,2)):
    vertices = [w for k in range(depth+1) for w in product(range(q),repeat=k)]
    for v in product(vertices,repeat=4):
        x,y,z = sorted(four(*v))
        assert x <= y == z
        checks += 1
high, low = Q(88064,305), Q(79872,305)
delta = Q(2048,305)
assert (high-low)/4 == delta
assert high-2*delta == low+2*delta > low
assert high-2*(delta-Q(1,305)) > low+2*(delta-Q(1,305))
print(f"{checks} exact primitive quartets; A01 perturbation arithmetic passed")
