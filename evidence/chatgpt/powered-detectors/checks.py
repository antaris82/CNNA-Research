from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

def norm(state):
    return sum(x*x for x in state.values())

def push(state, order):
    y = {}
    for (j, port, n), x in state.items():
        y[j, port, n + int(port in ("opt", "out"))] = x
    for j in order:
        m = state.get((j, "mat", 0), Q())
        r = state.get((j, "store", 0), Q())
        v = y.get((j, "out", 0), Q())
        y[j, "mat", 0], y[j, "opt", 0] = y.get((j, "opt", 0), Q()), -m
        # Solve the two midpoint equations by elimination.
        a, b = r - m*v, v + m*r
        w = (b + m*a)/(1+m*m)
        y[j, "store", 0], y[j, "out", 0] = a - m*w, w
        assert (a-m*w)**2 + w*w == r*r + v*v
    assert norm(state) == norm(y)
    return {i:x for i,x in y.items() if x}

def test(state):
    global count
    z = push(state, [0,1])
    assert z == push(state, [1,0])
    count += 1
    return z

count = 0
values = [Q(i,2) for i in range(-4,5)]
for r,s,x,y in product(values, repeat=4):
    z = {(0,"store",0):r,(1,"store",0):s,(0,"opt",-1):x,(1,"opt",-1):y}
    for n in range(1,6):
        z = test(z)
        for j,t,u in [(0,x,r),(1,y,s)]:
            v = 2*u*t/(1+t*t)
            assert z.get((j,"mat",0),0) == (t if n == 1 else 0)
            assert z.get((j,"out",0),0) == (v if n == 2 else 0)
            if n >= 2:
                assert z.get((j,"opt",n-2),0) == -t
                assert z.get((j,"out",n-2),0) == v
                assert u*u == z.get((j,"store",0),0)**2 + v*v
    if r*r == s*s and x*x == y*y:
        assert z.get((0,"out",3),0)**2 == z.get((1,"out",3),0)**2

for m,r,v,t in product(values, repeat=4):
    z = test({(0,"mat",0):m,(0,"store",0):r,(0,"out",-1):v,(0,"opt",-1):t})
    assert z.get((0,"out",0),0) == (2*m*r+(1-m*m)*v)/(1+m*m)
    if not m:
        assert z.get((0,"out",0),0) == v

for d in range(1,11):
    for t in values:
        z = {(0,"store",0):Q(3),(0,"opt",-1):t,(0,"opt",-1-d):Q(1)}
        for n in range(1,d+4):
            z = test(z)
            expected = 6*t/(1+t*t) if n==2 else 3*(1-t*t)/(1+t*t) if n==d+2 else 0
            assert z.get((0,"out",0),0) == expected

# Independent controls on the previous shared reflection.
def scatter(a,b,c):
    k = Q(2,3)*(a+b+c)
    return a-k,b-k,c-k
assert scatter(3,0,0) == (1,-2,-2)
assert scatter(2,-2,0) == (2,-2,0)
assert scatter(0,0,3) == (-2,-2,1)
assert scatter(2,-2,3) == (0,-4,1)

# Separate scalar model with ordered access to one shared supply.
a = Q(8,9)
b = (1-a)*a
residue = (1-a)**2
assert (a,b,residue) == (Q(8,9),Q(8,81),Q(1,81))
for n in range(1,51):
    series = sum(residue**k for k in range(n))
    assert a*series == 9*b*series and (a+b)*series+residue**n == 1
print(count, "exact updates checked in both orders")
