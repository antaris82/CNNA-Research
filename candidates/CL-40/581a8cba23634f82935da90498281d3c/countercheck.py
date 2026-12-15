from fractions import Fraction as Q
from itertools import product
from random import Random

def add(x,y):
    return tuple(a+b for a,b in zip(x,y,strict=True))

def scl(a,x):
    return tuple(a*b for b in x)

def basis(n,i):
    return tuple(Q(j==i) for j in range(n))

def cliff(x,y):
    out=[Q(0)]*8
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            swaps=sum((i>>h&1)*(j>>l&1) for h in range(3) for l in range(h))
            out[i^j]+=(-1)**swaps*a*b
    return tuple(out)

def rev(x):
    return tuple((-1)**(g*(g-1)//2)*x[i] for i in range(8) for g in [i.bit_count()])

def ham(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)

def star(x):
    return (x[0],-x[1],-x[2],-x[3])

def lift(x):
    a,b,c,d=x
    return a,0,0,-d,0,c,-b,0

def par(x):
    a,b,c,d=x
    return a,b,c,0,d,0,0,0

def action(B,x):
    b12,b13,b14,b23,b24,b34=B
    a,b,c,d=x
    return b12*b+b13*c+b14*d, -b12*a+b23*c+b24*d, -b13*a-b23*b+b34*d, -b14*a-b24*b-b34*c

def left_right(B,x):
    a,b,c,d,e,f=B
    return scl(-1,add(ham((0,a+f,b-e,c+d),x),ham(x,(0,a-f,b+e,c-d))))

e=[basis(4,i) for i in range(4)]
marks=[scl(s,u) for u in e for s in (-1,1)]
assert ham(e[1],e[3])==scl(-1,e[2])
assert cliff(lift(e[1]),lift(e[3]))==scl(-1,lift(e[2]))
assert lift(e[1])!=lift(scl(-1,e[1]))
for q,r in product(marks,repeat=2):
    assert lift(ham(q,r))==cliff(lift(q),lift(r))

rng=Random(40139)
def sample(n):
    return tuple(Q(rng.randrange(-40,41),rng.randrange(1,10)) for _ in range(n))

for _ in range(120):
    B,x,y=sample(6),sample(4),sample(4)
    assert lift(ham(x,y))==cliff(lift(x),lift(y))
    assert lift(star(x))==rev(lift(x))
    assert scl(2,action(B,x))==left_right(B,x)
    assert (x[0]**2-sum(a*a for a in x[1:]))==cliff(par(x),(x[0],-x[1],-x[2],0,-x[3],0,0,0))[0]
    for q in marks:
        out=ham(ham(q,x),star(q))
        assert x[0]==out[0]
        assert par(out)==cliff(cliff(lift(q),par(x)),rev(lift(q)))
print('64 ordered fixture products; 480 rational algebra/action/form checks; 1,920 marked conjugation/scalar checks.')
