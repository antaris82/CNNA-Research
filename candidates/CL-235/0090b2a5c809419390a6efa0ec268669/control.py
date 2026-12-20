from fractions import Fraction as Q
from itertools import product
vals=(Q(-1),Q(-1,3),Q(0),Q(1,2),Q(1))
vecs=list(product(vals,repeat=2))
def energy_delta(x,y):
    return sum(((a-b)**2 for a,b in zip(x,y)),Q(0))
n=0
for a,b,w in product(vecs,repeat=3):
    mid=tuple((u+v)/2 for u,v in zip(a,b))
    ob=energy_delta(a,b)/4
    near=energy_delta(w,mid)
    d1,d2=energy_delta(w,a),energy_delta(w,b)
    assert (d1+d2)/2==ob+near
    slack=max(d1,d2)-ob
    assert near<=slack
    n+=2
for t in vals:
    a,b,w=(Q(-1),Q(0)),(Q(1),Q(0)),(Q(0),t)
    assert energy_delta(w,a)==energy_delta(w,b)==1+t*t
    assert energy_delta(w,(0,0))==t*t
print(f'{n} exact rational budget checks and {len(vals)} sharp orthogonal slack fixtures')
