from fractions import Fraction as Q
from itertools import product

zero = Q(0)

def dot(x,y):
    return sum((a*b for a,b in zip(x,y)),zero)

def delta(x,y):
    d = tuple(a-b for a,b in zip(x,y))
    return dot(d,d)

def P(k,x):
    return x[:k+1]+(zero,)*(len(x)-k-1)

def step(j,x,c):
    out = list(x)
    if c and j+2 < len(x):
        out[j+1],out[j+2] = out[j+2],c*out[j+1]
    return tuple(out)

def run(x,cs):
    X = [x]
    for j,c in enumerate(cs):
        X.append(step(j,X[-1],c))
    return X

checks = 0
for x in [(Q(1,3),Q(-2,5),Q(3,7),Q(-4,9),Q(5,11),Q(-6,13),Q(7,15)),
          (zero,Q(1),zero,zero,zero,zero,zero),
          tuple(map(Q,[1,0,0,0,0,0,0]))]:
    for cs in product((-1,0,1),repeat=len(x)-2):
        X = run(x,cs)
        energy = dot(x,x)
        R = [P(k,X[k+1]) for k in range(len(X)-1)]
        for k,r in enumerate(R):
            d = energy-dot(r,r)
            assert d >= 0
            checks += 1
            for l in range(k,len(R)):
                assert P(k,R[l]) == r
                assert dot(R[l],R[l])-dot(r,r) == delta(R[l],r)
                checks += 2
            for n in range(k+1,len(X)):
                assert P(k,X[n]) == r
                assert delta(X[n],r) == d
                checks += 2
                for m in range(k+1,len(X)):
                    assert delta(X[n],X[m]) <= 4*d
                    checks += 1
print(f'Finite rational tail-swap model: {checks} exact checks')

x = (zero,Q(1))+(zero,)*14
X = run(x,[1]*14)
assert all(P(k,X[k+1]) == (zero,)*16 for k in range(len(X)-1))
assert all(delta(X[n],X[m]) == 2 for n in range(len(X)) for m in range(n))
print('Negative control: every stabilized record zero, residual energy 1, pairwise squared distance 2')
