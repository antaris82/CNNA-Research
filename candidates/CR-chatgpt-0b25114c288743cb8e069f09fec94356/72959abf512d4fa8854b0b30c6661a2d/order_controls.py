"""Finite exact checks. These are independent algebra controls, not CNNA dynamics."""
from fractions import Fraction as Q
from itertools import product, permutations

def turn(t):
    return ((1-t*t)/(1+t*t), 2*t/(1+t*t))

def mul(z, w):
    a,b = z
    c,d = w
    return (a*c-b*d, a*d+b*c)

one = Q(1), Q(0)
quarter = Q(0), Q(1)

def seq(ts):
    z = one
    for t in ts:
        z = mul(z, turn(Q(t)))
    return z

assert seq([1,1,-2]) == (Q(3,5),Q(4,5))
assert seq([1,-1]) == one
print("Zero scalar sum can give (3/5,4/5) or identity on finite blocks.")
xs = [v for k in range(1,33) for v in (Q(1,k),Q(-1,k))]
cases = 0
for d in range(len(xs)+1):
    for n in range(d,len(xs)+1):
        block = xs[d:n]
        left = [xs[d]] if d%2 and d<n else []
        right = [xs[n-1]] if n%2 and d<n else []
        assert sum(block) == sum(left+right)
        assert seq(block) == seq(left+right)
        cases += 1
print(cases, "paired cuts including both parities, empty and one-term tails")
for n in range(1,65):
    block = [Q(n,n*n+j*(j+1)) for j in range(n)]
    assert seq(block) == quarter
    assert sum(x*x for x in block) <= Q(1,n)
print("64 rational control blocks with input square sum at most 1/n and exact quarter turn")

def compose(f,g):
    return tuple(f[i] for i in g)
r,h,I = (1,2,0),(0,2,1),(0,1,2)
r2 = compose(r,r)
actions = {compose(a,b) for a in (I,r,r2) for b in (I,h)}
assert actions == set(permutations(range(3)))
s = Q(-1,32)
L = (2*s,-s,-s)
assert L[compose(r,h)[1]] == Q(-1,16) and L[compose(h,r)[1]] == Q(1,32)
assert len({tuple((L[a[j]],L[r[a[j]]]) for j in (0,1)) for a in actions}) == 6
print("All six abstract permutations distinguished by two inputs and two read times")
def g(x):
    return x[0]**2-x[1]**2
def sq(x):
    return sum(a*a for a in x)
def step(x,b):
    return (-x[1],x[0]) if b else (x[1],x[0])
def trace(x,n):
    if n == 0:
        return ()
    if g(x) == 0:
        return None
    b = g(x)<0
    rest = trace(step(x,b),n-1)
    if rest is not None:
        return (b,)+rest
tests = robust = 0
for x in product(range(-4,5),repeat=2):
    for dx in product(range(-2,3),repeat=2):
        y = tuple(a+Q(b,8) for a,b in zip(x,dx))
        dist2 = sq(tuple(Q(b,8) for b in dx))
        # (norm x + norm y)^2 <= 2*(norm x^2 + norm y^2)
        upper = 8*(sq(x)+sq(y))*dist2
        assert (g(x)-g(y))**2 <= upper
        tests += 1
        if g(x)**2 > upper:
            assert trace(x,7) == trace(y,7) and trace(x,7) is not None
            robust += 1
assert trace((1,1),1) is None
assert trace((1,1+Q(1,999)),1) != trace((1,1-Q(1,999)),1)
print(tests,"finite norm bounds,",robust,"strict seven-step controls, and a tie with opposite perturbations")
print("The last controls use planar isometries and a coordinate projection only.")
