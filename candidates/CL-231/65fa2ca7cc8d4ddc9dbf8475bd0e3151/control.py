from fractions import Fraction as Q
from itertools import product

axes = tuple(tuple(Q(i == j) for i in range(3)) for j in range(3))
dot = lambda x, y: sum((a*b for a,b in zip(x,y)), Q(0))
minus = lambda x, y: tuple(a-b for a,b in zip(x,y))
distance = lambda x, y: dot(minus(x,y), minus(x,y))

def reflect(normal, x):
    return minus(x, tuple(2*dot(normal,x)*a for a in normal))

def normal(row, q):
    t = Q(1, q)
    return tuple((1-t*t)/(1+t*t) if i == row else
                 2*t/(1+t*t) if i == (row+1)%3 else Q(0)
                 for i in range(3))

def run(word, x):
    for row,q in reversed(word):
        x = reflect(normal(row,q),x)
    return x

def sign(word, x):
    return tuple(a*(-1)**sum(j==i for j,_ in word) for i,a in enumerate(x))

checks = 0
for q in range(2, 15):
    for r in range(5):
        for rows in product(range(3), repeat=r):
            w = tuple((row,q+i%3) for i,row in enumerate(rows))
            v = tuple(reversed(w))
            for e in axes:
                y = run(w, e)
                assert dot(y,y) == 1
                assert sign(w,e) == sign(v,e)
                assert distance(y,sign(w,e)) <= Q(8*r*r,q)
                assert distance(run(w+w,e),e) <= Q(32*r*r,q)
                assert distance(y,run(v,e)) <= Q(32*r*r,q)
                checks += 5

e = axes[0]
w = ((0,3),(1,4))
assert run(w,e) != run(tuple(reversed(w)),e)
prev = None
for tick in range(1, 25):
    q = 2**(tick+2)
    a = ((0,q),) if tick % 2 else ()
    b = ((0,2*q),(1,2*q),(1,2*q)) if tick % 2 else ((1,2*q),(1,2*q))
    assert sign(a,e) == sign(b,e)
    assert distance(run(a,e),run(b,e)) <= Q(8,q)
    if prev is not None:
        assert distance(run(a,e),prev) >= Q(1)
    prev = run(a,e)
print(f'{checks} exact rational checks on surrogate words; one noncommuting pair and 24 oscillating-parity stages')
