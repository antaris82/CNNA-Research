from fractions import Fraction as Q
from random import Random

Z=Q(0)
zero=(Z,Z)
empty=(Z,Z,zero,zero)
rng=Random(295)
tests=0
def check(x):
    global tests
    assert x
    tests+=1
def read(x,i): return x.get(i,empty)
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def mag(a): return sum(x*x for x in a)
def turn(k): return ((1-k*k)/(1+k*k),2*k/(1+k*k))
def trim(x): return {i:r for i,r in x.items() if r!=empty}
def hit(x,grid,rev=False):
    y=dict(x)
    for i in grid:
        r,l,a,b=read(x,i)
        u=turn(r*l)
        if rev: u=(u[0],-u[1])
        y[i]=(r,l,mul(u,a),mul(u,b))
    return trim(y)
def fly(x,rev=False):
    d=-1 if rev else 1
    sites={i+v for i in x for v in (-d,d)}
    return trim({j:(read(x,j-d)[0],read(x,j+d)[1],read(x,j-d)[2],read(x,j+d)[3]) for j in sites})
def step(x,g): return fly(hit(x,g))
def back(x,g): return hit(fly(x,True),g,True)
def energy(x): return sum(r*r+l*l+mag(a)+mag(b) for r,l,a,b in x.values())
def ran(): return Q(rng.randrange(-3,4),rng.randrange(1,5))
def state(): return trim({i:(ran(),ran(),(ran(),ran()),(ran(),ran())) for i in range(-8,9)})
for _ in range(32):
    x=state()
    g={i for i in range(-12,13) if rng.randrange(2)}
    y=x
    for n in range(7):
        for j in range(-15,16):
            r,l,a,b=read(y,j)
            R,L=read(x,j-n),read(x,j+n)
            check(r==R[0]);check(l==L[1])
            check(mag(a)==mag(R[2]));check(mag(b)==mag(L[3]))
            check(r*l==R[0]*L[1])
        z=step(y,g)
        check(energy(z)==energy(y))
        check(back(z,g)==y)
        check(step(y,list(sorted(g)))==step(y,list(sorted(g,reverse=True))))
        y=z
    # Perturb every exterior cell and grid choice, preserve central inputs.
    y=state()
    y.update({j:read(x,j) for j in range(-4,5)})
    y=trim(y)
    k={j for j in range(-12,13) if rng.randrange(2) and abs(j)>4}|{j for j in g if abs(j)<=4}
    for n in range(5):
        for j in range(-4+n,5-n):
            check(read(x,j)==read(y,j))
        x=step(x,g);y=step(y,k)
for a in range(-3,4):
    g=set(range(-20,21))
    x={a:(Q(1),Q(1),(Q(1),Z),(Q(1),Z))}
    check(step(x,g)!=step(x,set()))
    for n in range(10):
        for j in range(-15,16):
            r,l,u,v=read(x,j)
            check(mag(u)==(1 if j==a+n else 0))
            check(mag(v)==(1 if j==a-n else 0))
            if n: check(mag(u)*mag(v)==0)
        x=step(x,g)
    for n in range(9):
        x=trim({a-n:(Q(1),Z,zero,zero),a+n:(Z,Q(1),zero,zero)}) if n else {a:(Q(1),Q(1),zero,zero)}
        for m in range(10):
            for j in range(-15,16):
                r,l,_,_=read(x,j)
                check(r*l==(1 if m==n and j==a else 0))
            x=step(x,g)
print('EXACT_RATIONAL_PASS',tests)
