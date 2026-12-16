from fractions import Fraction as Q
from itertools import product

chart = [Q(-2), Q(-1, 3), Q(0), Q(1, 3), Q(2)]
errors = [Q(-1, 5),Q(0),Q(1, 5)]
parameters = [Q(i, 7) for i in range(-14, 15)]
pairs = [((1-a*a)/(1+a*a),2*a/(1+a*a)) for a in parameters] + [(Q(-1),Q(0))]
good = singular = tight = checks = 0
for c,s in pairs:
    assert c*c+s*s == 1
    assert (s == 0) == all(c*x+s*y == c*x for x,y in product(chart,repeat=2))
    if not s:
        singular += 1
        continue
    good += 1
    assert s != -s
    for x,y,du,dv in product(chart,chart,errors,errors):
        future = c*x+s*y
        assert (future-c*x)/s == y
        observed = ((future+dv)-c*(x+du))/s
        err = abs(observed-y)
        bound = (abs(dv)+abs(c)*abs(du))/abs(s)
        assert err <= bound
        if not du:
            assert err == abs(dv)/abs(s)
        tight += err == bound
        checks += 1
print(f'exact rational circle: {good} nonsingular and {singular} singular charts')
print(f'reconstruction and noise: {checks} checks, {tight} attained bounds, exit 0')
