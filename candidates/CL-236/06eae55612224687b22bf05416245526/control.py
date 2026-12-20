from fractions import Fraction as Q
from itertools import product
V=(Q(-1),Q(-1,3),Q(0),Q(1))
def loss(a,b,w):
    return (w[0]-a[0])**2+(w[1]-a[1])**2+(w[0]-b[0])**2
count=0
for a0,a1,b0 in product(V,repeat=3):
    a,b=(a0,a1),(b0,)
    mid=(a0+b0)/2
    best=loss(a,b,(mid,a1,Q(0)))
    for w in product(V,repeat=3):
        p=(w[0]-mid)**2
        upper=p+(w[1]-a1)**2
        e=loss(a,b,w)-best
        assert e==upper+p
        assert upper<=e and 2*p<=e
        assert (e==2*p)==(w[1]==a1)
        assert e==loss(a,b,(w[0],w[1],Q(11)))-best
        count+=4
assert loss((Q(0),Q(-1)),(Q(0),),(Q(0),Q(0),Q(1)))==1
assert loss((Q(0),Q(-1)),(Q(0),),(Q(0),Q(-1),Q(1)))==0
print(f'{count} exact rational checks and 2 sibling-surplus controls')
