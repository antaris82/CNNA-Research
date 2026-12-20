from fractions import Fraction as Q
from itertools import product

scalars = (Q(-1),Q(-1,3),Q(0),Q(2,5),Q(1))
states = tuple(product(scalars,repeat=4))
words = [w for n in range(6) for w in product((False,True),repeat=n)]

def step(u,x):
    r,a,b,d = x
    return (r,a,-b,d) if u else (r,b,a,-d)

def run(w,x):
    for u in w:
        x = step(u,x)
    return x

def M(x):
    return x[:2]

def triple(u,x):
    return M(x),M(step(u,x)),M(run((u,not u),x))

def E(x):
    return sum((v*v for v in x), Q(0))

def all_reads(x):
    return tuple(M(run(w,x)) for w in words)

records = [(triple(False,x),triple(True,x),all_reads(x)) for x in states]
checks = 0
for a,b,c in records:
    for aa,bb,cc in records:
        assert (a==aa)==(b==bb)==(c==cc)
        checks += 1

x = (Q(1),Q(0),Q(1,3),Q(0))
y = (Q(1),Q(0),Q(-1,3),Q(0))
assert E(x)==E(y)
assert run((False,True),x)!=run((True,False),x)
for n in range(40):
    w = (True,)*n
    assert M(run(w,x))==M(run(w,y))
    ax = M(run(w+(False,),x))
    ay = M(run(w+(False,),y))
    assert ax!=ay and ax!=tuple(-v for v in ay)
assert x != x[:-1]+(Q(1),) and all_reads(x)==all_reads(x[:-1]+(Q(1),))
print(f'{checks} exact rational surrogate equivalence checks; 40 delayed switches; invisible nonzero difference')
